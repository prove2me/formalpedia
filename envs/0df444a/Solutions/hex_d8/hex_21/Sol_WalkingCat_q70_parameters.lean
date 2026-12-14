-- Prove2me | solution 1 for WalkingCat.q70_parameters
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:18:54.392022+00:00
-- url     : https://prove2.me/submissions/e911b5d7-0037-49bf-97ed-9f92c58c7e61

import Mathlib
import Definitions.hex_85.hex_b1.Def_BBCode_Setting
import Definitions.hex_00.hex_07.Def_WalkingCat_Codes

namespace WalkCertificate

inductive Tree where
  | z
  | d (checks : List Nat)
  | p (check : Nat) (steps : List Tree)

def eligible (row : Nat → List Nat) (blocked k : Nat) : List Nat :=
  (row k).filter (fun q => !(blocked.testBit q))

def availableMask (mask banned : Nat) : Nat := mask ^^^ (mask &&& banned)

def checkDisjoint (masks : Nat → Nat) (blocked : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | used, r :: rs =>
    let remain := availableMask (masks r) blocked
    (used &&& remain) == 0 && checkDisjoint masks blocked (used ||| remain) rs

def checkBranches {α : Type} (test : Nat → Nat → α → Bool) :
    List Nat → List α → Nat → Bool
  | [], [], _ => true
  | q :: qs, c :: cs, blocked =>
    let banned := blocked ||| (1 <<< q)
    test q banned c && checkBranches test qs cs banned
  | _, _, _ => false

def check (rows : Nat → List Nat) (masks syndrome logical : Nat → Nat) :
    Nat → Nat → Nat → Nat → Tree → Bool
  | 0, s, l, _, _ => s != 0 || l == 0
  | fuel+1, s, l, blocked, t =>
    match t with
    | .z => s == 0 && l == 0
    | .d rs =>
      decide (fuel + 1 < rs.length) &&
        rs.all (fun r => s.testBit r) &&
        checkDisjoint masks blocked 0 rs
    | .p r ts =>
      s.testBit r && checkBranches
        (fun q banned c => check rows masks syndrome logical fuel
          (s ^^^ syndrome q) (l ^^^ logical q) banned c)
        (eligible rows blocked r) ts blocked

end WalkCertificate

namespace WalkCertificate

local instance : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
local instance : Std.Commutative Nat.xor := ⟨Nat.xor_comm⟩

def foldBits (f : Nat → Nat) (s : Finset Nat) : Nat := s.fold Nat.xor 0 f

@[simp] theorem foldBits_empty (f : Nat → Nat) : foldBits f ∅ = 0 := rfl

theorem foldBits_insert {f : Nat → Nat} {s : Finset Nat} {q : Nat} (h : q ∉ s) :
    foldBits f (insert q s) = foldBits f s ^^^ f q := by
  rw [foldBits, Finset.fold_insert h, Nat.xor_comm]
  rfl

theorem foldBits_split {f : Nat → Nat} {u t : Finset Nat} (h : u ⊆ t) :
    foldBits f u ^^^ foldBits f (t \ u) = foldBits f t := by
  have hd : Disjoint u (t \ u) := Finset.disjoint_sdiff
  have he : u.disjUnion (t \ u) hd = t := by
    ext i
    simp only [Finset.mem_disjUnion, Finset.mem_sdiff]
    exact ⟨fun k => k.elim (fun hi => h hi) And.left,
      fun ht => if hu : i ∈ u then Or.inl hu else Or.inr ⟨ht, hu⟩⟩
  have hf := @Finset.fold_disjUnion Nat Nat Nat.xor _ _ f u (t \ u) 0 0 hd
  rw [he] at hf
  simpa [foldBits, show Nat.xor 0 0 = 0 by rfl] using hf.symm

theorem bitZeroOfAll {f : Nat → Nat} {s : Finset Nat} {r : Nat}
    (h : ∀ q ∈ s, (f q).testBit r = false) : (foldBits f s).testBit r = false := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [foldBits_insert ha, Nat.testBit_xor,
      h a (Finset.mem_insert_self _ _),
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))]
    rfl

theorem oddHit {rows : Nat → List Nat} {syn : Nat → Nat} {u t : Finset Nat} {r b : Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hu : u ⊆ t) (hp : (foldBits syn u).testBit r = true) (hs : foldBits syn t = 0)
    (hb : ∀ q ∈ t \ u, b.testBit q = false) :
    ∃ q ∈ eligible rows b r, q ∈ t \ u := by
  by_contra h
  push_neg at h
  have hn : ∀ q ∈ t \ u, (syn q).testBit r = false := by
    intro q hq
    cases hbit : (syn q).testBit r
    · rfl
    · have hr : q ∈ rows r := (hm q (Finset.mem_sdiff.mp hq).1 r).mpr hbit
      have hh : q ∈ eligible rows b r := by simp [eligible, hr, hb q hq]
      exact (h q hh hq).elim
  have he := congrArg (fun x => Nat.testBit x r) (foldBits_split (f := syn) hu)
  rw [Nat.testBit_xor, hp, bitZeroOfAll hn, hs] at he
  simp at he

theorem mem_available {row : List Nat} {m b q : Nat}
    (hm : (m.testBit q = true) ↔ q ∈ row) :
    (availableMask m b).testBit q = true ↔ q ∈ row.filter (fun j => !(b.testBit j)) := by
  rw [availableMask, Nat.testBit_xor, Nat.testBit_and, List.mem_filter, ← hm]
  cases m.testBit q <;> cases b.testBit q <;> decide

theorem packedAvoid {masks : Nat → Nat} {blocked used q : Nat} {rs : List Nat}
    (h : checkDisjoint masks blocked used rs = true)
    (hq : used.testBit q = true) :
    ∀ r ∈ rs, (availableMask (masks r) blocked).testBit q = false := by
  induction rs generalizing used with
  | nil => simp
  | cons r rs ih =>
    have hh : (used &&& availableMask (masks r) blocked) = 0 ∧
      checkDisjoint masks blocked (used ||| availableMask (masks r) blocked) rs = true := by
      simpa only [checkDisjoint, Bool.and_eq_true, beq_iff_eq] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have h0 := congrArg (fun n => Nat.testBit n q) hh.1
      simpa [Nat.testBit_and, hq] using h0
    · exact ih hh.2 (by simp [Nat.testBit_or, hq]) v hv

theorem countGroups {R : Finset Nat} {rows : Nat → List Nat} {masks : Nat → Nat}
    {blocked used : Nat} {rs : List Nat}
    (hm : ∀ q ∈ R, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hc : checkDisjoint masks blocked used rs = true)
    (h : ∀ r ∈ rs, ∃ q ∈ eligible rows blocked r, q ∈ R) : rs.length ≤ R.card := by
  induction rs generalizing R used with
  | nil => simp
  | cons r rs ih =>
    have hc' : checkDisjoint masks blocked (used ||| availableMask (masks r) blocked) rs = true := by
      exact (by simpa only [checkDisjoint, Bool.and_eq_true] using hc : _ ∧ _).2
    obtain ⟨q, hq, hRq⟩ := h r List.mem_cons_self
    have hbit : (used ||| availableMask (masks r) blocked).testBit q = true := by
      rw [Nat.testBit_or, (mem_available (hm q hRq r)).mpr hq]
      simp
    have hp : ∀ l ∈ rs, ∃ j ∈ eligible rows blocked l, j ∈ R.erase q := by
      intro l hl
      obtain ⟨j, hj, hRj⟩ := h l (List.mem_cons_of_mem _ hl)
      refine ⟨j, hj, Finset.mem_erase.mpr ⟨?_, hRj⟩⟩
      rintro rfl
      have no := packedAvoid hc' hbit l hl
      rw [(mem_available (hm j hRj l)).mpr hj] at no
      contradiction
    have hB := ih (fun j hj => hm j (Finset.mem_of_mem_erase hj)) hc' hp
    have hN := Finset.card_erase_lt_of_mem hRq
    simp only [List.length_cons]
    omega

theorem branchesSound {α : Type} {test : Nat → Nat → α → Bool}
    {qs : List Nat} {cs : List α} {b : Nat} {R : Finset Nat}
    (hc : checkBranches test qs cs b = true)
    (hR : ∀ j ∈ R, b.testBit j = false)
    (hex : ∃ j ∈ qs, j ∈ R) :
    ∃ q ∈ R, ∃ c b', test q b' c = true ∧
      (∀ j ∈ R.erase q, b'.testBit j = false) := by
  induction qs generalizing cs b with
  | nil => simp at hex
  | cons q qs ih =>
    cases cs with
    | nil => simp [checkBranches] at hc
    | cons c cs =>
      simp only [checkBranches, Bool.and_eq_true] at hc
      have hb' (j : Nat) (hj : j ∈ R) (hne : j ≠ q) :
          (b ||| (1 <<< q)).testBit j = false := by
        rw [Nat.testBit_or, hR j hj, Bool.false_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        simp [Ne.symm hne]
      by_cases hq : q ∈ R
      · refine ⟨q, hq, c, b ||| (1 <<< q), hc.1, ?_⟩
        intro j hj
        obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hj
        exact hb' j hm hn
      · apply ih hc.2 (fun j hj => hb' j hj (fun e => hq (e ▸ hj)))
        obtain ⟨j, hj, hjR⟩ := hex
        exact ⟨j, (List.mem_cons.mp hj).resolve_left (fun e => hq (e ▸ hjR)), hjR⟩

def IsBad (syn log : Nat → Nat) (S : Finset Nat) :=
  foldBits syn S = 0 ∧ foldBits log S ≠ 0

theorem checkSound {rows : Nat → List Nat} {masks syn log : Nat → Nat} {t : Finset Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hmasks : ∀ q ∈ t, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hbad : IsBad syn log t)
    (hmin : ∀ s ⊂ t, ¬ IsBad syn log s)
    (fuel : Nat) :
    ∀ (u : Finset Nat) (b : Nat) (tree : Tree),
      u ⊆ t → u.Nonempty → (t \ u).card ≤ fuel →
      (∀ q ∈ t \ u, b.testBit q = false) →
      check rows masks syn log fuel (foldBits syn u) (foldBits log u) b tree = false := by
  have noZero (u : Finset Nat) (hu : u ⊆ t) (hne : u.Nonempty) :
      foldBits syn u = 0 → foldBits log u = 0 → False := by
    intro hs hl
    obtain ⟨q, hq⟩ := hne
    have hlt : (t \ u) ⊂ t := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro eq
      have hh : q ∈ t \ u := by rw [eq]; exact hu hq
      exact (Finset.mem_sdiff.mp hh).2 hq
    apply hmin (t \ u) hlt
    obtain ⟨hbs, hbl⟩ := hbad
    have eS := foldBits_split (f := syn) hu
    have eL := foldBits_split (f := log) hu
    rw [hs, Nat.zero_xor, hbs] at eS
    rw [hl, Nat.zero_xor] at eL
    exact ⟨eS, eL ▸ hbl⟩
  induction fuel with
  | zero =>
    intro u b tree hu hne hcard hb
    have he : u = t := by
      apply Finset.eq_of_subset_of_card_le hu
      have hh := Finset.card_sdiff_add_card_eq_card hu
      omega
    subst u
    simp [check, hbad.1, hbad.2]
  | succ fuel ih =>
    intro u b tree hu hne hcard hb
    apply Bool.eq_false_iff.mpr
    intro hc
    cases tree with
    | z =>
      simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
      exact noZero u hu hne hc.1 hc.2
    | d rs =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
      have hB := countGroups (R := t \ u) (rows := rows)
        (fun q hq => hmasks q (Finset.mem_sdiff.mp hq).1) hc.2 fun r hr =>
          oddHit hm hu ((List.all_eq_true.mp hc.1.2) r hr) hbad.1 hb
      omega
    | p r cs =>
      simp only [check, Bool.and_eq_true] at hc
      obtain ⟨q, hq, c, b', hcheck, hb'⟩ := branchesSound hc.2 hb (oddHit hm hu hc.1 hbad.1 hb)
      have hq' := Finset.mem_sdiff.mp hq
      have hsubset : insert q u ⊆ t := Finset.insert_subset hq'.1 hu
      have hrest : t \ insert q u = (t \ u).erase q := by
        ext j
        simp [Finset.mem_sdiff, Finset.mem_erase, and_assoc, and_left_comm]
      have hcd : (t \ insert q u).card ≤ fuel := by
        rw [hrest, Finset.card_erase_of_mem hq]
        omega
      have hf := ih (insert q u) b' c hsubset (Finset.insert_nonempty _ _) hcd (hrest ▸ hb')
      rw [foldBits_insert hq'.2, foldBits_insert hq'.2, hcheck] at hf
      contradiction

end WalkCertificate

namespace WalkCertificate

theorem checkRootSound {rows : Nat → List Nat} {masks syn log : Nat → Nat} {t : Finset Nat}
    (hm : ∀ q ∈ t, ∀ r, q ∈ rows r ↔ (syn q).testBit r = true)
    (hmasks : ∀ q ∈ t, ∀ r, (masks r).testBit q = true ↔ q ∈ rows r)
    (hbad : IsBad syn log t) (hmin : ∀ s ⊂ t, ¬ IsBad syn log s)
    {q fuel : Nat} (hq : q ∈ t) (hcard : t.card ≤ fuel + 1) (tree : Tree)
    (hcheck : check rows masks syn log fuel (syn q) (log q) (1 <<< q) tree = true) : False := by
  have hsub : ({q} : Finset Nat) ⊆ t := Finset.singleton_subset_iff.mpr hq
  have hc : (t \ {q}).card ≤ fuel := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
    omega
  have hb (j : Nat) (hj : j ∈ t \ {q}) : (1 <<< q).testBit j = false := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    have hn : j ≠ q := by simpa using (Finset.mem_sdiff.mp hj).2
    simp [Ne.symm hn]
  have hf := checkSound hm hmasks hbad hmin fuel {q} (1 <<< q) tree
    hsub (Finset.singleton_nonempty _) hc hb
  have hSyn : foldBits syn {q} = syn q := by
    change Nat.xor (syn q) 0 = syn q
    exact Nat.xor_zero _
  have hLog : foldBits log {q} = log q := by
    change Nat.xor (log q) 0 = log q
    exact Nat.xor_zero _
  rw [hSyn, hLog] at hf
  rw [hcheck] at hf
  contradiction

end WalkCertificate

namespace WalkCertificate

def pickParity (picks : List Nat) (v : Nat) : Bool :=
  picks.foldr (fun j u => v.testBit j ^^ u) false

@[simp] theorem pickParity_zero (p : List Nat) : pickParity p 0 = false := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    change (Nat.testBit 0 r ^^ pickParity rs 0) = false
    simp [ih]

theorem pickParity_xor (p : List Nat) (a b : Nat) :
    pickParity p (a ^^^ b) = (pickParity p a ^^ pickParity p b) := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    change ((a ^^^ b).testBit r ^^ pickParity rs (a ^^^ b)) =
      ((a.testBit r ^^ pickParity rs a) ^^ (b.testBit r ^^ pickParity rs b))
    rw [Nat.testBit_xor, ih]
    cases a.testBit r <;> cases b.testBit r <;>
      cases pickParity rs a <;> cases pickParity rs b <;> rfl

theorem parityTransfer {q f : Nat → Nat} {U : Finset Nat} {r : Nat} {p : List Nat}
    (he : ∀ i ∈ U, (f i).testBit r = pickParity p (q i)) :
    (foldBits f U).testBit r = pickParity p (foldBits q U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert i U hi ih =>
    rw [foldBits_insert hi, foldBits_insert hi, Nat.testBit_xor, pickParity_xor,
      he i (Finset.mem_insert_self _ _), ih (fun j hj => he j (Finset.mem_insert_of_mem hj))]

theorem zeroEquivalent {n c : Nat} (base full : Nat → Nat) (picks : Nat → List Nat)
    (bound : ∀ q : Fin n, base q.val < 2 ^ c)
    (lookup : ∀ q : Fin n, ∀ r, (full q.val).testBit r = pickParity (picks r) (base q.val))
    (hprefix : ∀ r : Fin c, picks r.val = [r.val])
    (U : Finset Nat) (hu : ∀ q ∈ U, q < n) :
    foldBits full U = 0 ↔ foldBits base U = 0 := by
  have hh (r : Nat) := parityTransfer (q := base) (f := full) (U := U) (r := r) (p := picks r)
    fun j h => lookup ⟨j, hu j h⟩ r
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    by_cases hr : r < c
    · have h' := hh r
      rw [h, show picks r = [r] from hprefix ⟨r, hr⟩] at h'
      simpa [pickParity] using h'.symm
    · simp only [Nat.zero_testBit]
      exact bitZeroOfAll (fun q hq => Nat.testBit_lt_two_pow
        ((bound ⟨q, hu q hq⟩).trans_le (Nat.pow_le_pow_right (by decide) (by omega))))
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    rw [hh r, h, pickParity_zero]
    simp

end WalkCertificate

namespace BBCode

open Matrix

private def negGrp (l m : ℕ) : Grp l m ≃ Grp l m where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg

private def dualQubit (l m : ℕ) : Qubit l m ≃ Qubit l m :=
  (Equiv.sumCongr (negGrp l m) (negGrp l m)).trans (Equiv.sumComm _ _)

private theorem dualQubit_involutive {l m : ℕ} : Function.Involutive (dualQubit l m) := by
  intro q
  rcases q with x | x <;> simp [dualQubit, negGrp]

private theorem hz_from_hx {l m : ℕ} (A B : Poly l m) :
    (HX A B).submatrix (negGrp l m) (dualQubit l m) = HZ A B := by
  ext g q
  rcases q with x | x <;>
    simp [HX, HZ, circulant, Matrix.submatrix, dualQubit, negGrp, sub_eq_add_neg, add_comm]

private theorem hx_from_hz {l m : ℕ} (A B : Poly l m) :
    (HZ A B).submatrix (negGrp l m) (dualQubit l m) = HX A B := by
  rw [← hz_from_hx A B]
  ext g q
  simp only [Matrix.submatrix_apply, (dualQubit_involutive q)]
  change HX A B (-(-g)) q = HX A B g q
  rw [neg_neg]

private theorem ker_equiv {R R' C C' : Type} [Fintype C] [Fintype C'] (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) (v : C → ZMod 2) :
    (M.submatrix er ec) *ᵥ (v ∘ ec) = (M *ᵥ v) ∘ er := by
  funext i
  exact ec.sum_comp (fun j => M (er i) j * v j)

private theorem rows_equiv {R R' C C' : Type} (M : Matrix R C (ZMod 2))
    (er : R' ≃ R) (ec : C' ≃ C) :
    rowSpace (M.submatrix er ec) =
      (rowSpace M).map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ec).toLinearMap := by
  rw [rowSpace, rowSpace, Submodule.map_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨M (er i), ⟨er i, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨i, rfl⟩, rfl⟩
    refine ⟨er.symm i, ?_⟩
    funext j
    change M (er (er.symm i)) (ec j) = M i (ec j)
    rw [er.apply_symm_apply]

private theorem dual_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsXLogical A B v) :
    IsZLogical A B (v ∘ dualQubit l m) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_from_hz A B, ker_equiv, hker]
    rfl
  · rw [← hz_from_hx A B, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v := (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (dualQubit l m)).injective he
    exact he' ▸ hw

private theorem weight_equiv {C C' : Type} [Fintype C] [Fintype C'] (ec : C' ≃ C) (v : C → ZMod 2) :
    weight (v ∘ ec) = weight v := by
  classical
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, Function.comp_apply]
  exact ec.sum_comp (fun x => if v x ≠ 0 then 1 else 0)

end BBCode

namespace BBCode

open Matrix

private def shiftEquiv {G : Type} [AddGroup G] (g : G) : G ≃ G where
  toFun x := x + g
  invFun x := x - g
  left_inv := fun _ => add_sub_cancel_right _ _
  right_inv := fun _ => sub_add_cancel _ _

private def shiftQubit {l m : ℕ} (g : Grp l m) : Qubit l m ≃ Qubit l m :=
  Equiv.sumCongr (shiftEquiv g) (shiftEquiv g)

private theorem hx_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HX A B).submatrix (shiftEquiv g) (shiftQubit g) = HX A B := by
  ext i q
  rcases q with a | b <;>
    simp [HX, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem hz_shift {l m : ℕ} (A B : Poly l m) (g : Grp l m) :
    (HZ A B).submatrix (shiftEquiv g) (shiftQubit g) = HZ A B := by
  ext i q
  rcases q with a | b <;>
    simp [HZ, circulant, Matrix.submatrix, shiftEquiv, shiftQubit, add_sub_add_right_eq_sub]

private theorem shift_logical {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) (g : Grp l m) :
    IsZLogical A B (v ∘ shiftQubit g) := by
  obtain ⟨hker, hrow⟩ := hv
  constructor
  · rw [← hx_shift A B g, ker_equiv, hker]
    rfl
  · rw [← hz_shift A B g, rows_equiv]
    rintro ⟨w, hw, he⟩
    apply hrow
    have he' : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (shiftQubit g)).injective he
    exact he' ▸ hw

private theorem anchored {l m : ℕ} [NeZero l] [NeZero m] (A B : Poly l m)
    (v : Qubit l m → ZMod 2) (hv : IsZLogical A B v) :
    ∃ w, IsZLogical A B w ∧ weight w = weight v ∧
      (w (Sum.inl 0) ≠ 0 ∨ w (Sum.inr 0) ≠ 0) := by
  classical
  have hn : v ≠ 0 := fun h => hv.2 (h ▸ Submodule.zero_mem _)
  obtain ⟨q, hq⟩ : ∃ q, v q ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  rcases q with a | b
  · refine ⟨v ∘ shiftQubit a, shift_logical A B v hv a, weight_equiv _ _, Or.inl ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq
  · refine ⟨v ∘ shiftQubit b, shift_logical A B v hv b, weight_equiv _ _, Or.inr ?_⟩
    simpa [shiftQubit, shiftEquiv] using hq

end BBCode

namespace BBCode
open Matrix

private def grpIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m) ≃ Grp l m :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (ZMod.finEquiv l).toEquiv (ZMod.finEquiv m).toEquiv)

private def qubitIndex (l m : ℕ) [NeZero l] [NeZero m] : Fin (l*m+l*m) ≃ Qubit l m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (grpIndex l m) (grpIndex l m))

private def bitZ (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bitZ_xor (a b : Bool) : bitZ (a ^^ b) = bitZ a + bitZ b := by
  cases a <;> cases b <;> decide

private theorem bitZ_eq_zero (b : Bool) : bitZ b = 0 ↔ ¬ b := by cases b <;> decide

private theorem nonzero_bitZ (b : Bool) : bitZ b ≠ 0 ↔ b = true := by cases b <;> decide

private def packBits {n : ℕ} (f : Fin n → ZMod 2) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn (fun i => decide (f i ≠ 0)))).cast List.length_ofFn

private theorem get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    (packBits f).getLsbD i = decide (f i ≠ 0) := by
  unfold packBits
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simpa using i.isLt), Option.getD_some, List.getElem_ofFn]

private theorem bitZ_get_pack {n : ℕ} (f : Fin n → ZMod 2) (i : Fin n) :
    bitZ ((packBits f).getLsbD i) = f i := by
  rw [get_pack]
  have hz : ∀ x : ZMod 2, bitZ (decide (x ≠ 0)) = x := by decide
  exact hz _

private theorem cpop_sum {n k : ℕ} (b : BitVec n) :
    b.cpopNatRec k 0 = ∑ i : Fin k, (b.getLsbD i).toNat := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_add, ih, Fin.sum_univ_castSucc]
    simp [Nat.add_comm]

private theorem cpop_weight {n : ℕ} (v : Fin n → ZMod 2) :
    (packBits v).cpop.toNat = weight v := by
  rw [BitVec.toNat_cpop, cpop_sum]
  simp only [weight, Finset.card_eq_sum_ones, Finset.sum_filter, get_pack]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : v i ≠ 0 <;> simp [h]

private def parity {n : ℕ} (b : BitVec n) (s : List (Fin n)) : Bool :=
  s.foldr (fun i acc => b.getLsbD i ^^ acc) false

private def maskRow {n : ℕ} (s : List (Fin n)) (j : Fin n) : ZMod 2 :=
  (s.map (fun i => if j = i then (1 : ZMod 2) else 0)).sum

private theorem dot_mask {n : ℕ} (s : List (Fin n)) (v : Fin n → ZMod 2) :
    maskRow s ⬝ᵥ v = bitZ (parity (packBits v) s) := by
  induction s with
  | nil => simp [maskRow, parity, bitZ, dotProduct]
  | cons i rest ih =>
    have hs : maskRow (i :: rest) = (fun j => if j = i then 1 else 0) + maskRow rest := rfl
    rw [hs, add_dotProduct, ih]
    have hi : (fun j => if j = i then 1 else 0) ⬝ᵥ v = v i := by
      simp [dotProduct, ite_mul]
    rw [hi]
    change v i + bitZ (parity (packBits v) rest) =
      bitZ ((packBits v).getLsbD i ^^ parity (packBits v) rest)
    rw [bitZ_xor, bitZ_get_pack]

end BBCode

namespace BBCode

open Matrix Module

private def matrixEntriesDecidable {r c : Type} [Fintype r] [Fintype c]
    (A B : Matrix r c (ZMod 2)) : Decidable (∀ i j, A i j = B i j) :=
  @Fintype.decidableForallFintype r _
    (fun i => @Fintype.decidableForallFintype c _
      (fun j => let d : DecidableEq (ZMod 2) := inferInstance; d (A i j) (B i j)) _) _

private theorem matrixByEntries {r c : Type} [Fintype r] [Fintype c]
    {A B : Matrix r c (ZMod 2)}
    (h : @decide _ (matrixEntriesDecidable A B) = true) : A = B :=
  Matrix.ext (@of_decide_eq_true _ (matrixEntriesDecidable A B) h)

private theorem rankCertificate {r c : Type} [Fintype r] [Fintype c] {k : ℕ}
    (M : Matrix r c (ZMod 2)) (s : Fin k → r) (t : Fin k → c)
    (I : Matrix (Fin k) (Fin k) (ZMod 2)) (U : Matrix r (Fin k) (ZMod 2))
    (hinv : M.submatrix s t * I = 1) (hfac : U * M.submatrix s id = M) :
    M.rank = k := by
  apply le_antisymm
  · calc
      M.rank = (U * M.submatrix s id).rank := congrArg Matrix.rank hfac.symm
      _ ≤ U.rank := Matrix.rank_mul_le_left _ _
      _ ≤ k := by simpa only [Fintype.card_fin] using U.rank_le_card_width
  · calc
      k = (M.submatrix s t * I).rank := by rw [hinv, Matrix.rank_one, Fintype.card_fin]
      _ ≤ (M.submatrix s t).rank := Matrix.rank_mul_le_left _ _
      _ ≤ M.rank := M.rank_submatrix_le _ _

private theorem rowEqualsKernel {r s c : Type} [Fintype r] [Fintype s] [Fintype c]
    (H : Matrix r c (ZMod 2)) (M : Matrix s c (ZMod 2))
    (ho : M * Hᵀ = 0) (hr : M.rank + H.rank = Fintype.card c) :
    rowSpace H = LinearMap.ker M.mulVecLin := by
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + _ = _ at hdim
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  change Submodule.span (ZMod 2) (Set.range (Matrix.row H)) = _
  rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
  apply Submodule.eq_of_le_of_finrank_le
  · rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ho, Matrix.mulVecLin_zero]
  · change _ ≤ Hᵀ.rank
    rw [Matrix.rank_transpose]
    omega

private def binaryRow {n : ℕ} (m : ℕ) (i : Fin n) : ZMod 2 :=
  bitZ (m.testBit i)

end BBCode

namespace BBCode

open Matrix

private theorem indexZ {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (v : Qubit l m → ZMod 2) :
    let e := qubitIndex l m
    let f := grpIndex l m
    IsZLogical A B v ↔
      (HX A B).submatrix f e *ᵥ (v ∘ e) = 0 ∧
      (v ∘ e) ∉ rowSpace ((HZ A B).submatrix f e) := by
  dsimp only
  rw [IsZLogical, ker_equiv, rows_equiv]
  constructor
  · rintro ⟨hker, hrow⟩
    refine ⟨by rw [hker]; rfl, ?_⟩
    rintro ⟨w, hw, he⟩
    apply hrow
    have hv : w = v :=
      (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (qubitIndex l m)).injective he
    exact hv ▸ hw
  · rintro ⟨hker, hrow⟩
    refine ⟨?_, fun hv => hrow ⟨v, hv, rfl⟩⟩
    funext j
    obtain ⟨i, rfl⟩ := (grpIndex l m).surjective j
    exact congrFun hker i

set_option maxHeartbeats 2000000 in
private theorem distanceCertificate {l m : ℕ} [NeZero l] [NeZero m]
    (A B : Poly l m) (n k d x : ℕ)
    (hn : n = 2 * (l * m)) (hk : x + x + k = 2 * (l * m))
    (e0 : qubitIndex l m ⟨0, by have := NeZero.ne (l*m); omega⟩ = Sum.inl 0)
    (e1 : qubitIndex l m ⟨l*m, by have := NeZero.ne (l*m); omega⟩ = Sum.inr 0)
    (checks : Fin (l*m) → List (Fin (l*m+l*m))) {s : ℕ}
    (logs : Fin s → List (Fin (l*m+l*m)))
    (hrX : ((HX A B).submatrix (grpIndex l m) (qubitIndex l m)).rank = x)
    (hX : (HX A B).submatrix (grpIndex l m) (qubitIndex l m) = fun i => maskRow (checks i))
    (horth : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) *
      ((HZ A B).submatrix (grpIndex l m) (qubitIndex l m))ᵀ = 0)
    (hrC : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i)) :
        Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2)).rank + x = l*m+l*m)
    (lower : ∀ w : Fin (l*m+l*m) → ZMod 2,
      (w ⟨0, by have := NeZero.ne (l*m); omega⟩ ≠ 0 ∨
        w ⟨l*m, by have := NeZero.ne (l*m); omega⟩ ≠ 0) →
      weight w < d →
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) →
      (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) →
      (∀ v, weight v < weight w →
        (∀ i, maskRow (checks i) ⬝ᵥ v = 0) → ¬ (∃ j, maskRow (logs j) ⬝ᵥ v ≠ 0)) →
      False)
    (upper : ∃ w : Fin (l*m+l*m) → ZMod 2,
      (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) ∧ weight w = d) :
    WalkingCat.HasParameters A B n k d := by
  let e := qubitIndex l m
  let f := grpIndex l m
  let X := (HX A B).submatrix f e
  let Z := (HZ A B).submatrix f e
  let M : Matrix (Fin (l*m) ⊕ Fin s) (Fin (l*m+l*m)) (ZMod 2) :=
    Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))
  have hrHX : (HX A B).rank = x := by simpa only [Matrix.rank_submatrix] using hrX
  have hrHZ : (HZ A B).rank = x := by
    rw [← hz_from_hx A B, Matrix.rank_submatrix, hrHX]
  have hrZ : Z.rank = x := by simpa [Z] using hrHZ
  have hK : rowSpace Z = LinearMap.ker M.mulVecLin := by
    apply rowEqualsKernel Z M horth
    rw [hrZ, Fintype.card_fin]
    exact hrC
  have characterize (w : Fin (l*m+l*m) → ZMod 2) :
    X *ᵥ w = 0 ∧ w ∉ rowSpace Z ↔
    (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧ (∃ j, maskRow (logs j) ⬝ᵥ w ≠ 0) := by
    have hx : X *ᵥ w = 0 ↔ ∀ i, maskRow (checks i) ⬝ᵥ w = 0 := by
      change _ at hX
      rw [show X = _ from hX]
      exact ⟨fun h i => congrFun h i, funext⟩
    have hm : w ∈ rowSpace Z ↔ (∀ i, maskRow (checks i) ⬝ᵥ w = 0) ∧
        (∀ j, maskRow (logs j) ⬝ᵥ w = 0) := by
      rw [hK, LinearMap.mem_ker]
      change M *ᵥ w = 0 ↔ _
      constructor
      · intro h
        exact ⟨fun i => congrFun h (Sum.inl i), fun j => congrFun h (Sum.inr j)⟩
      · rintro ⟨a, b⟩
        funext q
        rcases q with i | j
        · exact a i
        · exact b j
    rw [hx, hm]
    constructor
    · rintro ⟨h, hn⟩
      refine ⟨h, ?_⟩
      by_contra! he
      exact hn ⟨h, he⟩
    · rintro ⟨h, i, hi⟩
      exact ⟨h, fun h' => hi (h'.2 i)⟩
  have ofIndexed (z : Fin (l*m+l*m) → ZMod 2)
      (hz : (∀ i, maskRow (checks i) ⬝ᵥ z = 0) ∧
        (∃ j, maskRow (logs j) ⬝ᵥ z ≠ 0)) :
      IsZLogical A B (z ∘ e.symm) := by
    apply (indexZ A B _).mpr
    have he : (z ∘ e.symm) ∘ e = z := funext fun i => congrArg z (e.symm_apply_apply i)
    change X *ᵥ ((z ∘ e.symm) ∘ e) = 0 ∧ ((z ∘ e.symm) ∘ e) ∉ rowSpace Z
    rw [he]
    exact (characterize z).mpr hz
  have hdist : ∀ v, IsZLogical A B v → d ≤ weight v := by
    have aux : ∀ N : ℕ, ∀ v, weight v = N → IsZLogical A B v → d ≤ N := by
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro v hvn hv
        obtain ⟨w, hw, hweight, hanchor⟩ := anchored A B v hv
        let z := w ∘ e
        have hzW : weight z = N := (weight_equiv e w).trans (hweight.trans hvn)
        obtain ⟨hc, hj⟩ := (characterize z).mp ((indexZ A B w).mp hw)
        by_contra! hlt
        have ha : z ⟨0, by have := NeZero.ne (l*m); omega⟩ ≠ 0 ∨
            z ⟨l*m, by have := NeZero.ne (l*m); omega⟩ ≠ 0 := by
          change w (e ⟨0, by have := NeZero.ne (l*m); omega⟩) ≠ 0 ∨
            w (e ⟨l*m, by have := NeZero.ne (l*m); omega⟩) ≠ 0
          rw [show e ⟨0, _⟩ = _ from e0, show e ⟨l*m, _⟩ = _ from e1]
          exact hanchor
        apply lower z ha (hzW ▸ hlt) hc hj
        intro z' hz' hzc hzl
        have hweight' := weight_equiv e.symm z'
        exact (not_lt_of_ge (ih _ (by omega) _ rfl (ofIndexed z' ⟨hzc, hzl⟩))) (by omega)
    intro v hv
    exact aux _ v rfl hv
  refine ⟨hn, by unfold NumLogical; rw [hrHX, hrHZ]; exact hk, ?_, ?_⟩
  · obtain ⟨w, hs⟩ := upper
    let v := w ∘ e.symm
    have he : v ∘ e = w := funext fun i => congrArg w (e.symm_apply_apply i)
    refine ⟨v, Or.inr ((indexZ A B v).mpr ?_), ?_⟩
    · change X *ᵥ (v ∘ e) = 0 ∧ (v ∘ e) ∉ rowSpace Z
      rw [he]
      exact (characterize w).mpr ⟨hs.1, hs.2.1⟩
    · exact (weight_equiv e.symm w).trans hs.2.2
  · intro v hv
    rcases hv with h | h
    · simpa only [weight_equiv] using hdist _ (dual_logical A B v h)
    · exact hdist v h

end BBCode

namespace BBCode
open Matrix

private def mulRowBits : (n : ℕ) → ℕ → (Fin n → ℕ) → ℕ
  | 0, _, _ => 0
  | n + 1, a, b =>
    mulRowBits n a (fun i => b i.castSucc) ^^^ (if a.testBit n then b (Fin.last n) else 0)

private theorem binaryRow_xor {n : ℕ} (a b : ℕ) (i : Fin n) :
    binaryRow (a ^^^ b) i = binaryRow a i + binaryRow b i := by
  simp only [binaryRow, Nat.testBit_xor, bitZ_xor]

private theorem binary_mulRow {k n : ℕ} (a : ℕ) (b : Fin k → ℕ) (j : Fin n) :
    binaryRow (mulRowBits k a b) j = ∑ i, binaryRow a i * binaryRow (b i) j := by
  induction k with
  | zero => simp [mulRowBits, binaryRow, bitZ]
  | succ k ih =>
    rw [mulRowBits, binaryRow_xor, ih, Fin.sum_univ_castSucc]
    congr 1
    change binaryRow (if a.testBit k then b (Fin.last k) else 0) j =
      bitZ (a.testBit k) * binaryRow (b (Fin.last k)) j
    cases a.testBit k <;> simp [binaryRow, bitZ]

private def binaryMatrix {r c : ℕ} (data : Fin r → ℕ) : Matrix (Fin r) (Fin c) (ZMod 2) :=
  fun i => binaryRow (data i)

private theorem mulBinaryMatrix {r k c : ℕ} (a : Fin r → ℕ) (b : Fin k → ℕ)
    (out : Fin r → ℕ)
    (h : @decide _ (@Fintype.decidableForallFintype (Fin r)
      (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) = true) :
    binaryMatrix (c := k) a * binaryMatrix (c := c) b = binaryMatrix out := by
  have ho := @of_decide_eq_true _ (@Fintype.decidableForallFintype (Fin r)
    (fun i => mulRowBits k (a i) b = out i) (fun _ => Nat.decEq _ _) _) h
  ext i j
  change (∑ i', binaryRow (a i) i' * binaryRow (b i') j) = binaryRow (out i) j
  rw [← binary_mulRow, ho]

end BBCode

namespace BBCode
open Matrix WalkCertificate

private def valSupport {n : ℕ} (v : Fin n → ZMod 2) : Finset Nat :=
  (Finset.univ.filter (fun i => v i ≠ 0)).map Fin.valEmbedding

private theorem mem_valSupport {n : ℕ} (v : Fin n → ZMod 2) (i : Fin n) :
    i.val ∈ valSupport v ↔ v i ≠ 0 := by
  simp [valSupport, Finset.mem_map, Fin.valEmbedding]

private theorem mem_valSupport_lt {n : ℕ} {v : Fin n → ZMod 2} {q : Nat}
    (h : q ∈ valSupport v) : q < n := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
  exact i.isLt

private theorem valSupport_card {n : ℕ} (v : Fin n → ZMod 2) :
    (valSupport v).card = weight v := by
  simp [valSupport, weight]

private def indicator {n : ℕ} (s : Finset Nat) (i : Fin n) : ZMod 2 :=
  if i.val ∈ s then 1 else 0

private theorem valSupport_indicator {n : ℕ} (s : Finset Nat) (h : ∀ q ∈ s, q < n) :
    valSupport (indicator (n := n) s) = s := by
  ext q
  constructor
  · intro hq
    let i : Fin n := ⟨q, mem_valSupport_lt hq⟩
    have h1 := (mem_valSupport (indicator s) i).mp hq
    simpa [indicator, i] using h1
  · intro hq
    let i : Fin n := ⟨q, h q hq⟩
    exact (mem_valSupport (indicator s) i).mpr (by simp [indicator, i, hq])

private theorem bitZ_foldBits (col : Nat → Nat) (S : Finset Nat) (r : Nat) :
    bitZ ((foldBits col S).testBit r) = ∑ q ∈ S, bitZ ((col q).testBit r) := by
  induction S using Finset.induction_on with
  | empty => simp [bitZ]
  | insert q S hq ih =>
    rw [foldBits_insert hq, Nat.testBit_xor, bitZ_xor, ih, Finset.sum_insert hq, add_comm]

private theorem bitZ_col_dot {n : Nat} (v : Fin n → ZMod 2) (col : Nat → Nat) (r : Nat)
    (c : Fin n → ZMod 2) (hc : ∀ i : Fin n, c i = bitZ ((col i.val).testBit r)) :
    bitZ ((foldBits col (valSupport v)).testBit r) = c ⬝ᵥ v := by
  rw [bitZ_foldBits, valSupport, Finset.sum_map, Finset.sum_filter, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  change (if v i ≠ 0 then bitZ ((col i.val).testBit r) else 0) = c i * v i
  have hv : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases hv (v i) with h | h <;> simp [h, hc i]

private theorem foldZero_iff {n k : Nat} (v : Fin n → ZMod 2) (col : Nat → Nat)
    (c : Fin k → Fin n → ZMod 2) (hc : ∀ r : Fin k, ∀ i : Fin n,
      c r i = bitZ ((col i.val).testBit r.val))
    (hbound : ∀ i : Fin n, col i.val < 2 ^ k) :
    foldBits col (valSupport v) = 0 ↔ ∀ r : Fin k, c r ⬝ᵥ v = 0 := by
  constructor
  · intro h r
    rw [← bitZ_col_dot v col r.val (c r) (hc r), h]
    simp [bitZ]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro r
    have hz : Nat.testBit 0 r = false := by simp
    rw [hz]
    by_cases hr : r < k
    · let a : Fin k := ⟨r, hr⟩
      have he := bitZ_col_dot v col r (c a) (hc a)
      rw [h a] at he
      cases hb : (foldBits col (valSupport v)).testBit r
      · rfl
      · simp [hb, bitZ] at he
    · apply bitZeroOfAll
      intro q hq
      let a : Fin n := ⟨q, mem_valSupport_lt hq⟩
      change (col a.val).testBit r = false
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hbound a) (Nat.pow_le_pow_right (by decide) (by omega)))

private theorem reducedLower {n c b : Nat} (checks : Fin c → List (Fin n)) (logs : Fin b → List (Fin n))
    (rows : Nat → List Nat) (masks fullSyn syn log : Nat → Nat)
    (hrow : ∀ i : Fin n, ∀ r, i.val ∈ rows r ↔ (fullSyn i.val).testBit r = true)
    (hmask : ∀ i : Fin n, ∀ r, (masks r).testBit i.val = true ↔ i.val ∈ rows r)
    (hsame : ∀ u : Finset Nat, (∀ j ∈ u, j < n) → (foldBits fullSyn u = 0 ↔ foldBits syn u = 0))
    (hcheck : ∀ r : Fin c, ∀ i : Fin n, maskRow (checks r) i = bitZ ((syn i.val).testBit r.val))
    (hlog : ∀ r : Fin b, ∀ i : Fin n, maskRow (logs r) i = bitZ ((log i.val).testBit r.val))
    (hbSyn : ∀ i : Fin n, syn i.val < 2 ^ c)
    (hbLog : ∀ i : Fin n, log i.val < 2 ^ b)
    (q : Fin n) (fuel : Nat) (tree : Tree)
    (hcert : check rows masks fullSyn log fuel (fullSyn q) (log q) (1 <<< q.val) tree = true)
    (v : Fin n → ZMod 2) (hanchor : v q ≠ 0) (hw : weight v ≤ fuel + 1)
    (hS : ∀ r, maskRow (checks r) ⬝ᵥ v = 0) (hL : ∃ r, maskRow (logs r) ⬝ᵥ v ≠ 0)
    (hmin : ∀ w : Fin n → ZMod 2, weight w < weight v →
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) → ¬ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0)) :
    False := by
  have hBad (w : Fin n → ZMod 2) : IsBad fullSyn log (valSupport w) ↔
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) ∧ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0) := by
    unfold IsBad
    rw [hsame _ (fun _ => mem_valSupport_lt), foldZero_iff w syn (fun r => maskRow (checks r)) hcheck hbSyn,
      show (foldBits log (valSupport w) ≠ 0) ↔ ¬ (∀ r, maskRow (logs r) ⬝ᵥ w = 0) from
        not_congr (foldZero_iff w log (fun r => maskRow (logs r)) hlog hbLog)]
    push Not
    rfl
  have hmin' (s : Finset Nat) (hs : s ⊂ valSupport v) : ¬ IsBad fullSyn log s := by
    have ht : ∀ q ∈ s, q < n := fun q hq => mem_valSupport_lt (hs.le hq)
    let w := indicator (n := n) s
    have he : valSupport w = s := valSupport_indicator s ht
    have hlt : weight w < weight v := by
      rw [← valSupport_card w, ← valSupport_card v, he]
      exact Finset.card_lt_card hs
    rw [← he, hBad]
    exact fun h => hmin w hlt h.1 h.2
  apply checkRootSound (t := valSupport v) _ _ ((hBad v).mpr ⟨hS, hL⟩) hmin'
    (q := q.val) ((mem_valSupport v q).mpr hanchor) _ tree hcert
  · intro j hj r
    exact hrow ⟨j, mem_valSupport_lt hj⟩ r
  · intro j hj r
    exact hmask ⟨j, mem_valSupport_lt hj⟩ r
  · simpa only [valSupport_card] using hw

end BBCode

namespace BBCode
open Matrix
open WalkingCat

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def checks : Fin 35 → List (Fin 70) := ![[2, 10, 15, 20, 36, 40, 50], [3, 11, 16, 21, 37, 41, 51], [4, 12, 17, 22, 38, 42, 52], [0, 13, 18, 23, 39, 43, 53], [1, 14, 19, 24, 35, 44, 54], [7, 15, 20, 25, 41, 45, 55], [8, 16, 21, 26, 42, 46, 56], [9, 17, 22, 27, 43, 47, 57], [5, 18, 23, 28, 44, 48, 58], [6, 19, 24, 29, 40, 49, 59], [12, 20, 25, 30, 46, 50, 60], [13, 21, 26, 31, 47, 51, 61], [14, 22, 27, 32, 48, 52, 62], [10, 23, 28, 33, 49, 53, 63], [11, 24, 29, 34, 45, 54, 64], [0, 17, 25, 30, 51, 55, 65], [1, 18, 26, 31, 52, 56, 66], [2, 19, 27, 32, 53, 57, 67], [3, 15, 28, 33, 54, 58, 68], [4, 16, 29, 34, 50, 59, 69], [0, 5, 22, 30, 35, 56, 60], [1, 6, 23, 31, 36, 57, 61], [2, 7, 24, 32, 37, 58, 62], [3, 8, 20, 33, 38, 59, 63], [4, 9, 21, 34, 39, 55, 64], [0, 5, 10, 27, 40, 61, 65], [1, 6, 11, 28, 41, 62, 66], [2, 7, 12, 29, 42, 63, 67], [3, 8, 13, 25, 43, 64, 68], [4, 9, 14, 26, 44, 60, 69], [5, 10, 15, 32, 35, 45, 66], [6, 11, 16, 33, 36, 46, 67], [7, 12, 17, 34, 37, 47, 68], [8, 13, 18, 30, 38, 48, 69], [9, 14, 19, 31, 39, 49, 65]]
private def logs : Fin 6 → List (Fin 70) := ![[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 20, 21, 22, 23, 24], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 25, 26, 27, 28, 29], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 18, 19, 30, 31, 32, 33, 34], [2, 7, 9, 11, 12, 13, 14, 15, 17, 18, 19, 22, 25, 27, 28, 33, 35], [0, 1, 2, 4, 5, 6, 8, 9, 10, 11, 13, 16, 17, 18, 19, 21, 27, 30, 32, 33, 40], [1, 4, 8, 12, 15, 16, 18, 20, 26, 32, 45]]
private def matXBits : Fin 35 → ℕ := ![1127068139029508, 2254136278059016, 4508272556118032, 9016545112236033, 18032025072582658, 36066180448944256, 72132360897888512, 144264721795777024, 288529443591553056, 577024802322645056, 1154117774366216192, 2308235548732432384, 4616471097464864768, 9232942194929697792, 18464793674324641792, 36931768745359179777, 73863537490718359554, 147727074981436719108, 295454149962872422408, 590873397028632723472, 1224979134082449441, 2449958268164898882, 4899916536329797764, 9799833072627089672, 18482773437666296336, 39199332256278643745, 78398664512557287490, 156797329025114574980, 313594658049188962568, 591448749455565668880, 73787011517865034784, 147574023035730069568, 295148046071460139136, 590296092109634281728, 36894051649276363264]
private def matX : Matrix (Fin 35) (Fin 70) (ZMod 2) := binaryMatrix matXBits
private def matZ : Matrix (Fin 35) (Fin 70) (ZMod 2) :=
  fun i => binaryRow (![1190076477485350928, 2380152954970701825, 4760304844789514242, 9520609689579028484, 19041219379158056968, 38082447245171491329, 76164894490342981666, 152329754895825502276, 304659509791651004552, 609319019583302009104, 38046691162436157472, 76093382324872283200, 152185673934209812608, 304371347868419625216, 608742695736839250432, 36902496480545735681, 73804992961090455554, 147575083025068789764, 295150166050137579528, 590300332100275159056, 288266694411976736, 576533388791447616, 36174069995012224, 72348139990024448, 144696279980048896, 9224534221183255552, 18449068441326323712, 1157570239840391168, 2315140479680782336, 4630280959361564672, 295185095077864177664, 590370190122442358784, 37042247674892517376, 74084495349785034752, 148168990699570069504] i)
private def matFullBits : Fin 41 → ℕ := ![1127068139029508, 2254136278059016, 4508272556118032, 9016545112236033, 18032025072582658, 36066180448944256, 72132360897888512, 144264721795777024, 288529443591553056, 577024802322645056, 1154117774366216192, 2308235548732432384, 4616471097464864768, 9232942194929697792, 18464793674324641792, 36931768745359179777, 73863537490718359554, 147727074981436719108, 295454149962872422408, 590873397028632723472, 1224979134082449441, 2449958268164898882, 4899916536329797764, 9799833072627089672, 18482773437666296336, 39199332256278643745, 78398664512557287490, 156797329025114574980, 313594658049188962568, 591448749455565668880, 73787011517865034784, 147574023035730069568, 295148046071460139136, 590296092109634281728, 36894051649276363264, 32538623, 1041235936, 33287013375, 43391056516, 1113607581559, 35188735578386]
private def matFull : Matrix (Fin 41) (Fin 70) (ZMod 2) := binaryMatrix matFullBits

private theorem matchX : (HX q70A q70B).submatrix (grpIndex 7 5) (qubitIndex 7 5) = matX := by
  apply matrixByEntries
  decide +kernel

private theorem matchZ : (HZ q70A q70B).submatrix (grpIndex 7 5) (qubitIndex 7 5) = matZ := by
  apply matrixByEntries
  decide +kernel

private theorem matchChecks : matX = fun i => maskRow (checks i) := by
  apply matrixByEntries
  decide +kernel

private theorem matchFull : (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))).submatrix
    finSumFinEquiv.symm (Equiv.refl (Fin 70)) = matFull := by
  apply matrixByEntries
  decide +kernel

private theorem rank_matX : matX.rank = 32 := by
  let minor : Fin 32 → ℕ := ![558084, 1116168, 2232336, 4464641, 2147500034, 8945792, 17891584, 35783168, 71565344, 64, 143134720, 286269440, 572538880, 1145046016, 2048, 142737409, 285474818, 570425348, 1140883464, 65552, 2283798561, 272629826, 536871044, 1074266376, 33555489, 67110978, 4228, 8397064, 2684388384, 1073809472, 135296, 134488320]
  let inverse : Fin 32 → ℕ := ![734488866, 477932100, 1928024919, 2973476175, 3345664353, 2072514876, 512, 3924876409, 3572375413, 2982386354, 3103630439, 16384, 2669383470, 1312002386, 477320779, 1210173034, 3345140065, 921391959, 605495098, 2184655195, 1985555500, 1855591708, 1105454914, 602286952, 1708522104, 3920813177, 511502404, 1053462813, 1572818694, 2606468910, 3881995105, 1047583]
  let selected : Fin 32 → ℕ := fun i => matXBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33] i)
  let coefficients : Fin 35 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 15761407, 16777216, 33554432, 67108864, 134217728, 252706784, 268435456, 536870912, 1073741824, 2147483648, 4027548671]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matX.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 32) (Fin 32) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matXBits
    apply mulBinaryMatrix
    decide +kernel

private theorem rank_matFull : matFull.rank = 38 := by
  let minor : Fin 38 → ℕ := ![171799774212, 2164744, 4329488, 8658945, 17197187074, 68754112640, 69271808, 138543616, 277086240, 34913910848, 138547302400, 2216697856, 4433395712, 8866759680, 69273126912, 1107427329, 2214854658, 4429709316, 8858402824, 137975889936, 18257805345, 2155872322, 4311744644, 8590983432, 34493957153, 268437570, 536875140, 33562888, 90194347040, 8590002240, 135296, 1074012416, 32538623, 1041235936, 16107144191, 26211187332, 48455692151, 73082966290]
  let inverse : Fin 38 → ℕ := ![91894245884, 225469167676, 156552584122, 24116821764, 157953507724, 28246441482, 44261484546, 257311931976, 238165457008, 256369440899, 208794835376, 138631112514, 57241288702, 58031382914, 59335796379, 49072609676, 252002934452, 236141724086, 165541828430, 235381166817, 147833017984, 135140214512, 134993625024, 268111290168, 133154810588, 272265750262, 80156549236, 77944112757, 130799122300, 80738654732, 124457258684, 1572818694, 2606468910, 70962762228, 70377842314, 211782731827, 195619035026, 54327166260]
  let selected : Fin 38 → ℕ := fun i => matFullBits (![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40] i)
  let coefficients : Fin 41 → ℕ := ![1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152, 4194304, 8388608, 15761407, 16777216, 33554432, 67108864, 134217728, 252706784, 268435456, 536870912, 1073741824, 2147483648, 4027548671, 4294967296, 8589934592, 17179869184, 34359738368, 68719476736, 137438953472]
  apply rankCertificate (s := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40]) (t := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 40, 45, 50])
    (I := binaryMatrix inverse) (U := binaryMatrix coefficients)
  · have hm : matFull.submatrix ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40] ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 40, 45, 50] = binaryMatrix minor := by
      apply matrixByEntries
      decide +kernel
    have hi : (1 : Matrix (Fin 38) (Fin 38) (ZMod 2)) =
        binaryMatrix (fun i => (1 : ℕ) <<< i.val) := by
      apply matrixByEntries
      decide +kernel
    rw [hm, hi]
    apply mulBinaryMatrix
    decide +kernel
  · change binaryMatrix coefficients * binaryMatrix selected = binaryMatrix matFullBits
    apply mulBinaryMatrix
    decide +kernel

private theorem orthogonal :
    (Matrix.fromRows (fun i => maskRow (checks i)) (fun i => maskRow (logs i))) * matZᵀ = 0 := by
  have hz : matZᵀ = binaryMatrix ![32802, 65604, 131208, 262416, 524801, 1049664, 2099328, 4198656, 8397312, 16793632, 33589248, 67178496, 134356992, 268713984, 537396224, 1074855936, 2149711872, 4299423744, 8598847488, 17196679168, 35651585, 71303170, 142606340, 285212680, 537919504, 1140850720, 2281701440, 4563402880, 9126805760, 17213424128, 2147484673, 4294969346, 8589938692, 17179877384, 1073758224, 1082372, 2164744, 4329488, 8658945, 17317890, 34635904, 69271808, 138543616, 277086240, 554172480, 1108348928, 2216697856, 4433395712, 8866759680, 17733519360, 1107427329, 2214854658, 4429709316, 8858402824, 17716805648, 1077936161, 2155872322, 4311744644, 8590983432, 17181966864, 134218785, 268437570, 536875140, 33562888, 67125776, 4295001120, 8590002240, 17180004480, 1074012416, 2148024832] := by
    apply matrixByEntries
    decide +kernel
  have he : (matFull * matZᵀ) = 0 := by
    rw [hz, show (0 : Matrix (Fin 41) (Fin 35) (ZMod 2)) = binaryMatrix (fun _ => 0) by
      ext i j
      simp [binaryMatrix, binaryRow, bitZ]]
    apply mulBinaryMatrix
    decide +kernel
  ext i j
  obtain ⟨p, rfl⟩ := (finSumFinEquiv.symm : Fin (35+6) ≃ _).surjective i
  have hh := congrFun (congrFun (matchFull) p)
  have hc := congrFun (congrFun he p) j
  simp only [Matrix.mul_apply, Matrix.zero_apply] at hc ⊢
  simp_rw [← hh] at hc
  exact hc


open WalkCertificate
private def rowsData : Array (List Nat) := #[[2, 10, 15, 20, 36, 40, 50], [3, 11, 16, 21, 37, 41, 51], [4, 12, 17, 22, 38, 42, 52], [0, 13, 18, 23, 39, 43, 53], [1, 14, 19, 24, 35, 44, 54], [7, 15, 20, 25, 41, 45, 55], [8, 16, 21, 26, 42, 46, 56], [9, 17, 22, 27, 43, 47, 57], [5, 18, 23, 28, 44, 48, 58], [6, 19, 24, 29, 40, 49, 59], [12, 20, 25, 30, 46, 50, 60], [13, 21, 26, 31, 47, 51, 61], [14, 22, 27, 32, 48, 52, 62], [10, 23, 28, 33, 49, 53, 63], [11, 24, 29, 34, 45, 54, 64], [0, 17, 25, 30, 51, 55, 65], [1, 18, 26, 31, 52, 56, 66], [2, 19, 27, 32, 53, 57, 67], [3, 15, 28, 33, 54, 58, 68], [4, 16, 29, 34, 50, 59, 69], [0, 5, 22, 30, 35, 56, 60], [1, 6, 23, 31, 36, 57, 61], [2, 7, 24, 32, 37, 58, 62], [3, 8, 20, 33, 38, 59, 63], [4, 9, 21, 34, 39, 55, 64], [0, 5, 10, 27, 40, 61, 65], [1, 6, 11, 28, 41, 62, 66], [2, 7, 12, 29, 42, 63, 67], [3, 8, 13, 25, 43, 64, 68], [4, 9, 14, 26, 44, 60, 69], [5, 10, 15, 32, 35, 45, 66], [6, 11, 16, 33, 36, 46, 67], [7, 12, 17, 34, 37, 47, 68], [8, 13, 18, 30, 38, 48, 69], [9, 14, 19, 31, 39, 49, 65]]
private def masksData : Array Nat := #[1127068139029508, 2254136278059016, 4508272556118032, 9016545112236033, 18032025072582658, 36066180448944256, 72132360897888512, 144264721795777024, 288529443591553056, 577024802322645056, 1154117774366216192, 2308235548732432384, 4616471097464864768, 9232942194929697792, 18464793674324641792, 36931768745359179777, 73863537490718359554, 147727074981436719108, 295454149962872422408, 590873397028632723472, 1224979134082449441, 2449958268164898882, 4899916536329797764, 9799833072627089672, 18482773437666296336, 39199332256278643745, 78398664512557287490, 156797329025114574980, 313594658049188962568, 591448749455565668880, 73787011517865034784, 147574023035730069568, 295148046071460139136, 590296092109634281728, 36894051649276363264]
private def masks (q : Nat) := masksData[q]?.getD 0
private def syndromeData : Array Nat := #[34635784, 69271568, 138543105, 277086210, 554172420, 1108345088, 2216690176, 4433379360, 8866758720, 17733517440, 1107304449, 2214608898, 4429186052, 8858372104, 17716744208, 1074004001, 2148008002, 4295000196, 8590000392, 17180000784, 8389665, 16779330, 1052804, 2105608, 4211216, 268469280, 536938560, 33689728, 67379456, 134758912, 8591016960, 17182033920, 1078071296, 2156142592, 4312285184, 1074790416, 2149580801, 4299161602, 8598323204, 17196646408, 33554945, 67108898, 134217796, 268435592, 536871184, 1073758240, 2147484736, 4294969472, 8589938944, 17179877888, 525313, 34818, 69636, 139272, 278544, 16810016, 1114176, 2228352, 4456704, 8913408, 537920512, 35653632, 71307264, 142614528, 285229056, 17213456384, 1140916224, 2281832448, 4563664896, 9127329792]
private def syndrome (q : Nat) := syndromeData[q]?.getD 0
private def logicalData : Array Nat := #[21, 53, 29, 5, 53, 23, 23, 15, 55, 31, 19, 27, 43, 27, 11, 46, 54, 30, 62, 30, 33, 17, 9, 1, 1, 10, 34, 26, 10, 2, 20, 4, 52, 28, 4, 8, 0, 0, 0, 0, 16, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def logical (q : Nat) := logicalData[q]?.getD 0
private def rows (r : Nat) : List Nat := rowsData[r]?.getD []
private def baseSyn := syndrome
private def tree0 : Tree := .p 3 [.p 11 [.p 1 [.p 6 [.p 28 [.p 5 [.d [10,18],.d [0,20],.d [23,0],.d [1,10],.d [10,18],.d [15,18]],.d [3,15,18],.p 15 [.d [7,14],.d [33,10],.d [1,11],.d [24,5],.d [20,14]],.p 15 [.p 7 [.z,.z,.z,.z,.z],.d [33,10],.d [1,11],.d [5,20],.d [24,20]]],.d [1,23,20,24],.d [11,23,20,24],.p 23 [.d [33,0,24],.d [31,33,13],.d [18,15,27],.d [33,2,18],.d [33,2,13]],.p 23 [.d [31,33,5],.d [10,13,24],.d [31,2,18],.d [31,33,18],.d [31,33,13]],.p 16 [.d [23,4,15],.d [3,23,15],.d [11,33,18],.d [33,18,24],.d [33,26,24]]],.p 28 [.d [23,14,15,26],.d [6,33,5,25],.d [3,6,15,14],.p 6 [.d [1,33,25],.d [11,31,33],.p 15 [.d [7,31],.d [2,31],.d [1,11],.d [24,33],.d [33,20]],.d [10,25,26],.d [31,15,16]],.d [6,14,15,26]],.p 28 [.p 6 [.d [11,23,20],.p 23 [.d [31,2],.d [18,2],.d [31,33],.d [31,2],.d [31,2]],.p 23 [.d [0,15],.d [31,10],.d [33,2],.d [10,9],.d [10,13]],.d [31,16,15]],.d [31,33,5,25],.d [3,15,31,19],.p 14 [.d [15,31,4],.d [9,15,27],.d [24,31,33],.d [19,5,31],.d [19,4,15]],.p 15 [.d [7,18,33],.d [10,18,24],.d [1,11,33],.d [33,5,20],.d [24,33,18]]],.p 6 [.p 23 [.p 0 [.d [5,17],.d [22,10],.d [18,25],.d [31,5],.d [5,9],.d [25,5]],.d [31,18,15],.d [33,2,22],.d [19,15,22],.d [13,15,22]],.d [11,28,33,22],.d [28,33,22,25],.d [28,31,33,22],.d [28,16,22,25]],.p 6 [.p 23 [.d [26,0,15],.d [31,5,13],.d [33,5,26],.d [5,19,26],.d [5,13,20]],.d [11,28,26,33],.d [28,26,33,25],.d [28,31,33,25],.p 28 [.d [10,16,24],.d [3,5,26],.d [5,16,25],.d [5,16,25]]],.p 11 [.d [28,16,25,29],.p 6 [.d [16,23,24],.d [28,16,25],.d [28,31,16],.d [28,33,21]],.p 6 [.d [23,32,20],.d [28,33,25],.d [28,31,33],.d [16,28,25]],.p 6 [.d [21,23,20],.d [28,21,33],.d [28,31,33],.p 16 [.d [26,28],.p 3 [.z,.z,.z,.z],.d [21,28],.d [26,28]]]]],.p 6 [.p 15 [.p 2 [.d [24,16,23],.d [29,16,23],.d [29,32,16],.p 33 [.d [3,20],.d [15,7],.d [20,7],.d [20,7]],.d [6,7,23],.d [7,20,23]],.d [28,5,16,25],.p 33 [.d [3,10,25],.p 2 [.d [10,16],.d [16,29],.d [10,7],.d [6,27],.d [10,12]],.d [8,10,16],.d [10,16,25]],.p 11 [.d [1,20,21],.d [1,7,16],.d [1,16,29]],.p 5 [.d [20,24,22],.d [20,24,0],.d [10,24,16],.d [1,20,24],.d [20,23,24]],.p 20 [.d [25,8,23],.p 2 [.d [24,12],.d [10,7],.d [33,7],.d [6,7],.d [7,23]],.d [30,4,23],.d [6,23,29],.p 10 [.d [2,32],.d [5,16],.d [6,16],.d [0,16]]]],.p 1 [.d [23,15,16,29],.d [28,33,25,26],.d [28,31,33,22],.d [28,26,33,25],.d [11,28,31,33]],.p 28 [.d [1,23,16,25],.p 33 [.d [3,2,5],.d [15,16,27],.d [23,16,25],.d [2,8,5],.d [2,5,25]],.d [3,15,27,29],.d [15,14,16,29],.d [15,18,16,27]],.p 28 [.d [1,23,16,25],.d [31,33,5,25],.d [3,10,31,7],.d [10,24,31,16],.d [10,18,16,25]],.p 28 [.d [1,23,25,29],.p 10 [.d [2,27,25],.d [23,0,29],.p 15 [.d [2,5],.d [1,11],.d [20,24],.d [5,20]],.p 33 [.d [3,16],.d [23,2],.d [0,8],.p 0 [.z,.z,.z,.z,.z]],.d [20,33,5]],.p 3 [.d [16,15,8],.d [33,7,13],.d [33,24,25],.d [33,13,7]],.p 15 [.d [2,14,25],.d [10,24,25],.d [1,11,33],.d [33,5,25],.p 24 [.d [2,19],.d [7,33],.d [19,32],.d [3,29]]],.p 15 [.d [2,18,25],.d [10,18,25],.d [1,11,33],.d [24,33,5],.d [33,18,32]]]],.p 16 [.p 4 [.p 29 [.d [24,2,25],.d [24,7,26],.d [4,8,15],.p 10 [.d [2,25],.d [0,12],.d [5,12],.d [20,28],.d [6,15],.d [15,0]],.d [19,20,26]],.p 9 [.p 21 [.d [3,15],.d [0,15],.d [31,7],.d [11,17]],.d [4,26,15],.d [14,15,17],.d [26,0,15],.d [34,26,17],.d [19,25,26]],.d [34,14,20,22],.p 34 [.d [29,7,26],.d [3,24,25],.d [9,13,15],.p 26 [.d [9,21],.d [1,14],.d [13,28],.d [1,5],.d [12,28],.d [16,28]]],.p 29 [.d [34,20,19],.d [24,20,26],.d [34,8,10],.d [34,20,19]],.d [34,14,20,18]],.p 3 [.p 13 [.p 0 [.d [15,17],.d [5,18],.d [5,20],.d [21,30],.d [25,9],.d [10,30]],.d [8,26,15],.d [18,25,31],.p 25 [.d [8,30],.d [20,9],.d [0,20],.d [11,21],.d [34,20]],.p 3 [.d [24,25],.d [34,20]],.d [23,25,27]],.p 21 [.d [8,24,9],.d [8,24,31],.d [8,24,17],.d [11,8,24]],.p 21 [.d [8,34,31],.d [8,31,34],.p 8 [.d [34,30],.d [26,13],.d [4,25],.d [33,25],.d [18,20]],.d [11,8,34]],.d [21,8,28,34]],.p 21 [.p 26 [.d [1,33,9],.d [8,31,2],.d [1,33,5],.d [31,33,9],.d [16,12,31]],.p 3 [.p 8 [.d [24,33],.d [26,20],.d [4,13],.d [13,20],.d [33,12]],.d [8,34,2],.d [8,28,34]],.d [31,33,0,34],.p 33 [.d [6,7,23],.d [28,2,17],.d [15,20,23],.d [8,2,28],.d [2,28,17]],.p 11 [.p 7 [.d [24,33],.d [33,34],.d [15,32],.d [2,25],.d [3,2]],.d [1,33,34]]],.p 6 [.p 21 [.d [26,9,15],.d [3,8,15],.d [31,0,15],.p 7 [.d [24,17],.d [2,34],.d [2,20],.d [12,15],.d [3,28],.d [11,17]],.d [11,23,34]],.d [33,1,21,34],.d [33,21,28,27],.d [33,21,28,34]],.p 20 [.p 8 [.d [3,26,33],.d [21,13,33],.d [21,4,33],.d [21,12,15],.d [21,33,18]],.d [2,12,21,28],.d [21,30,10,34],.d [33,4,15,21],.d [30,33,10,21]]],.p 7 [.p 24 [.d [34,2,19,28],.p 29 [.d [19,4,12],.d [34,19,8],.d [34,19,28],.d [34,20,14]],.d [3,29,32,25],.p 29 [.d [32,4,12],.d [34,32,8],.d [34,32,33],.d [34,19,20]],.p 29 [.d [14,15,12],.d [34,14,32],.d [34,14,32],.d [34,19,20]]],.p 2 [.p 24 [.d [29,32,14],.d [3,29,25],.p 15 [.d [29,25],.d [29,5],.d [11,29],.d [34,5]],.d [29,14,25]],.p 32 [.d [5,20,22],.d [24,19,20],.d [1,22,10],.d [27,10,18]],.p 7 [.p 17 [.d [27,0],.d [34,28],.d [12,28],.p 3 [.z,.z,.z,.z],.d [7,21],.d [27,28]],.d [3,12,25],.d [12,21,28]],.p 20 [.d [8,23,30],.p 15 [.d [33,25],.d [11,10],.d [24,10],.d [10,33]],.d [25,4,23],.d [6,16,25],.d [29,10,25]],.p 6 [.p 20 [.d [23,8],.d [33,15],.d [23,25],.d [6,16],.d [29,10]],.d [33,1,27],.d [33,27,28],.d [16,27,28]],.p 16 [.d [12,20,21],.d [3,12,20],.p 6 [.d [12,23],.d [33,1],.d [33,28]],.d [20,12,28]]],.p 2 [.p 24 [.d [29,15,14],.d [3,29,32],.d [29,32,25],.d [15,29,32]],.p 15 [.p 5 [.d [32,12],.d [27,12],.d [10,27],.d [1,27],.d [27,30],.d [15,24]],.d [20,28,12],.d [11,10,1],.d [24,10,33],.d [10,34,28]],.d [32,15,12,23],.d [6,32,15,12],.p 16 [.d [32,15,21],.d [3,32,15],.d [6,20,32],.d [32,33,26]]],.p 12 [.p 29 [.d [2,24,20],.d [34,20,32],.d [34,32,33],.d [20,34,19]],.p 15 [.p 20 [.d [25,32],.d [15,30],.d [4,10],.d [6,16],.d [29,30]],.d [10,28,22],.d [11,20,1],.d [20,24,5],.d [34,20,28]],.d [15,17,32,8],.d [2,16,15,17],.d [15,17,32,26]],.p 3 [.d [16,15,32,8],.d [8,15,21,32],.p 24 [.d [2,29,15],.d [34,19,20],.d [32,34,20],.d [15,32,14]],.d [13,15,17,32]],.p 15 [.d [17,20,21,32],.d [28,10,17,21],.d [11,20,28,17],.d [20,24,5,17],.d [20,28,34,21]]],.p 1 [.p 18 [.p 0 [.d [5,17,20],.d [5,13,20],.p 25 [.d [8,10],.d [30,7],.d [0,30],.p 11 [],.d [15,30]],.d [5,21,23],.d [5,23,20],.d [25,5,23]],.p 8 [.p 30 [.d [25,23],.d [13,12],.d [20,13],.d [5,13],.d [16,13]],.d [3,16,25],.d [3,20,21],.d [13,20,26],.d [13,20,26],.d [18,33,25]],.p 13 [.d [0,30,33],.d [3,21,20],.d [25,31,33],.d [3,25,31],.d [23,25,27]],.p 23 [.d [6,28,4],.d [0,5,33],.d [2,4,25],.d [33,4,25],.d [13,33,4]],.p 8 [.p 23 [.d [6,28],.d [0,5],.d [30,2],.d [33,30],.d [13,33]],.d [3,16,23],.d [3,20,21],.d [4,23,25],.d [20,23,25]],.p 28 [.d [6,32,25],.p 15 [.d [23,7],.d [23,32],.d [23,32],.d [5,33]],.d [3,23,7],.d [23,14,20]]],.p 28 [.d [6,23,14,25],.p 15 [.d [7,32,33],.d [5,25,31],.d [33,10,24],.d [33,5,20]],.d [3,7,14,26],.d [24,33,25,26],.d [14,33,25,26]],.p 6 [.p 23 [.d [31,5,19],.d [18,19,20],.d [31,33,2],.p 31 [.d [21,20],.d [21,0],.d [6,9],.d [9,20]],.d [31,13,19]],.d [28,31,33,25],.p 28 [.p 15 [.d [2,5],.d [10,25],.d [33,20],.d [33,5]],.d [3,7,10],.d [10,14,25],.d [10,18,25]],.d [16,28,31,19]],.p 28 [.d [6,23,32,25],.p 15 [.d [7,33,5],.p 32 [.d [25,27],.d [10,2],.d [5,19],.d [28,5]],.d [32,33,20],.d [32,33,20]],.p 3 [.d [16,7,8],.d [33,7,13],.d [33,7,22],.d [33,7,13]],.p 14 [.d [24,33,4],.d [9,22,24],.d [19,22,20],.d [24,32,33],.d [24,32,4]],.p 18 [.d [5,33,25],.d [26,33,13],.d [23,31,20],.d [14,33,25],.p 8 [.d [30,33],.d [3,16],.d [3,33],.d [33,4],.d [20,25]]]],.p 26 [.d [16,21,28,4],.d [21,28,9,20],.p 18 [.d [28,0,8],.d [31,5,8],.d [4,5,13],.d [5,13,20],.p 32 [.d [22,8],.d [5,8],.d [5,2],.d [5,8]]],.p 22 [.d [28,0,12],.p 32 [.d [28,2],.d [15,27],.d [27,24],.d [18,27]],.d [4,5,25],.d [5,17,20],.p 18 [.d [0,8],.d [31,5],.d [4,5],.d [32,5]]],.p 16 [.d [3,5,20],.p 12 [.d [4,28],.d [7,33],.d [7,20],.d [22,2],.d [8,2]],.d [6,5,25]]]],.p 15 [.p 7 [.p 21 [.d [16,24,4],.d [24,26,9],.d [3,29,32],.d [24,31,0],.d [7,24,33]],.p 21 [.d [16,32,4],.d [26,32,9],.d [3,32,12],.d [31,32,0],.d [7,32,33]],.d [25,2,21,28],.p 3 [.d [16,32,8],.p 2 [.d [24,29],.d [8,10],.d [32,8],.d [6,32],.d [16,12]],.d [21,24,34],.d [21,2,13]],.d [2,17,20,28]],.p 21 [.p 16 [.d [3,4,5],.d [2,4,5],.d [6,4,5],.p 20 [.d [25,8],.d [2,7],.d [15,30],.d [33,10],.d [30,33]]],.p 26 [.d [1,9,10],.d [31,5,8],.d [1,9,10],.d [5,31,9],.d [16,5,31]],.p 3 [.d [16,5,13],.d [8,24,10],.d [7,28,8],.d [8,5,17]],.p 31 [.d [1,0,14],.d [1,6,0],.d [13,5,20],.p 6 [.d [28,0],.d [2,0],.d [16,0]],.p 10 [.d [32,2],.d [23,17],.d [15,0],.d [5,19],.d [0,29]]],.p 7 [.d [24,10,17],.d [2,5,17],.d [25,12,5],.d [3,28,20]]],.p 10 [.p 32 [.d [2,5,21],.d [2,21,28],.d [1,2,21],.d [2,21,18]],.p 5 [.d [32,21,27],.d [21,28,30],.p 1 [.d [0,18],.d [28,0],.d [6,0],.d [32,0]],.p 0 [.d [27,21],.d [25,21],.d [30,28],.d [25,21],.d [10,21]],.d [15,0,24]],.p 6 [.p 33 [.d [3,16],.d [2,21],.d [23,8],.d [23,21]],.d [1,21,19],.d [2,28,21],.d [16,20,28]],.p 0 [.d [21,27,28],.d [25,21,28],.d [5,21,28],.p 28 [.d [1,18],.d [6,23],.d [3,7],.d [24,31],.d [32,18]],.d [25,21,28]],.d [20,21,28,29]],.d [5,20,21,24,33],.p 25 [.d [21,28,34,30],.d [20,21,28,34],.p 7 [.d [20,24,21],.d [34,2,21],.d [20,3,12],.d [20,28,34]],.d [20,0,28,34]]]],.p 33 [.p 28 [.p 1 [.d [6,8,14,15],.d [31,8,15,16],.p 11 [.d [6,8,15],.p 8 [.d [15,18],.d [3,20],.d [13,20],.d [18,20],.d [33,18],.d [20,21]],.d [16,7,8],.d [1,16,8],.d [16,15,8]],.p 6 [.p 11 [.d [16,8],.d [7,8],.d [1,32],.d [15,21]],.d [16,8,15],.d [31,16,8],.p 8 [.d [20,18],.d [3,25],.d [13,26],.d [18,25],.d [33,18],.d [25,32]]],.d [6,26,5,25],.p 6 [.p 8 [.d [18,29],.d [3,20],.d [26,13],.d [18,20],.d [33,18],.d [20,22]],.d [11,2,8],.d [11,31,8],.p 11 [.d [16,8],.d [32,8],.d [21,18]]]],.p 23 [.p 0 [.d [6,8,17],.p 6 [.d [1,8],.d [1,8],.d [11,8],.d [16,27],.d [10,16],.p 8 [.z,.z,.z,.z,.z,.z]],.d [5,18,25],.p 25 [.d [30,6],.d [8,17],.d [0,8],.d [8,11],.d [15,8]],.d [6,8,9],.d [10,25,16]],.d [5,10,8,16],.d [33,5,2,25],.d [5,10,8,9],.d [5,10,13,16]],.p 3 [.d [15,23,6,21],.d [8,15,23,6],.d [8,15,23,6]],.d [15,23,6,8,14],.p 15 [.p 7 [.d [18,24,16],.d [18,6,12],.d [2,18,20],.d [32,11,18],.d [2,17,18]],.d [33,10,18,16],.p 1 [.d [11,14,20],.d [11,18,20],.d [18,20,24],.d [6,18,25],.d [6,32,18]],.p 5 [.d [18,20,24],.d [32,20,23],.d [10,18,24],.d [1,18,20],.d [18,32,20]],.d [18,20,32,34]]],.p 8 [.p 20 [.p 2 [.d [7,10,16],.d [7,16,27],.d [15,32,12],.d [33,7,10],.d [6,7,27],.d [7,10,30]],.p 4 [.p 10 [.d [2,21],.d [23,0],.d [15,28],.d [6,21],.d [0,19],.d [20,21]],.d [12,10,34],.d [16,9,10],.d [9,16,10],.d [8,16,10],.d [14,16,10]],.p 6 [.d [30,1,10],.d [1,30,10],.d [11,30,10],.p 2 [.d [19,30],.d [30,32],.d [15,7],.d [33,10],.d [16,10]],.p 30 [.d [25,31],.d [0,18],.d [12,31],.d [5,31],.d [16,31]]],.p 16 [.d [4,30,21],.p 6 [.d [11,30],.d [1,30],.d [11,2],.d [10,11]],.d [11,29,30],.p 2 [.d [12,19],.d [10,29],.d [15,29],.d [33,23],.d [6,29]],.p 26 [.d [21,29],.d [29,31],.p 8 [.z,.z,.z,.z],.d [1,29],.p 12 [.z,.z,.z,.z]]]],.p 3 [.d [25,10,16,24],.p 28 [.d [23,25,1],.d [15,13,16],.d [10,24,25],.d [10,18,25]],.p 25 [.d [13,30,10],.d [7,10,16],.d [0,9,16],.d [11,17,10],.d [15,17,16]]],.p 13 [.p 30 [.p 5 [.d [10,16],.d [0,23],.d [15,28],.d [10,1],.d [30,10],.d [15,10]],.d [0,18,12],.d [20,0,18],.d [0,18,16],.p 0 [.d [17,18],.d [5,18],.d [10,18],.d [25,10],.d [18,19]]],.d [25,23,16,31],.d [25,18,10,16],.d [3,25,18,10],.d [23,25,16,27]],.p 25 [.p 13 [.d [18,10,16],.d [30,9,10],.d [3,30,10],.d [23,30,27]],.p 4 [.d [21,10,12],.d [16,7,10],.d [12,29,9],.d [9,12,29],.p 20 [.d [30,29],.d [12,6],.d [12,7]],.d [12,14,18]],.p 0 [.d [17,10,16],.d [30,18,9],.d [5,23,4],.p 10 [.d [21,27],.d [5,28],.d [6,21],.p 0 [],.d [20,21]],.p 4 [.d [21,19],.d [12,9],.d [17,16],.d [16,22],.d [20,30],.d [9,18]]],.p 11 [.d [6,21,24],.p 6 [.d [1,21],.d [21,2],.p 21 [.z,.z,.z,.z,.z],.d [20,16]],.p 29 [.d [24,2],.d [24,7],.d [12,10],.d [20,34],.d [33,34]],.d [16,7,10],.d [15,16,1]],.p 15 [.d [7,4,10],.d [28,4,5],.d [11,10,4],.d [5,4,24]]],.p 33 [.p 23 [.d [28,25,1],.d [25,2,5],.d [13,18,10],.d [10,25,16],.d [13,10,12]],.p 25 [.d [13,29,30],.p 29 [.d [2,17],.d [19,16],.d [12,4],.d [6,7],.d [20,19]],.d [0,12,9],.d [11,12,10],.d [15,12,19]]],.d [18,25,10,16,22]],.p 15 [.p 20 [.p 23 [.d [28,1,16],.d [10,7,16],.d [18,7,16],.d [7,9,16],.d [13,7,16]],.d [2,8,23,25],.d [7,8,23,30],.d [6,7,8,23],.d [7,8,10,16]],.p 28 [.p 2 [.d [10,1,8],.p 20 [.d [32,16],.d [2,7],.d [8,25],.d [6,8],.d [10,8]],.d [10,7,1],.d [10,27,1],.d [10,12,1]],.d [3,23,2,25],.d [23,2,8,14],.p 23 [.d [2,18,25],.d [10,5,8],.d [10,18,9],.d [10,18,16]]],.p 2 [.p 11 [.d [6,23,8],.d [6,23,24],.d [1,20,24],.d [16,1,7],.d [16,1,24]],.d [10,11,8,27],.d [7,23,8,16],.p 20 [.d [6,23,30],.d [6,8,23],.d [8,11,23],.d [10,8,11]],.d [20,11,12,23]],.p 2 [.p 5 [.d [20,23,32],.p 20 [.d [23,16],.d [2,7],.d [8,23],.d [30,6],.d [10,30]],.d [10,8,16],.d [23,20,26],.d [23,20,14]],.d [10,24,8,16],.d [5,7,8,16],.p 20 [.p 5 [.d [32,6],.d [27,6],.d [10,27],.d [23,6],.d [23,6]],.d [5,6,8],.d [5,8,24],.d [10,8,16]],.d [20,5,12,24]],.p 2 [.p 20 [.d [25,23,24],.d [2,7,8],.d [8,23,24],.d [6,8,23],.d [10,8,16]],.d [10,32,8,16],.d [7,23,8,16],.p 20 [.d [25,6,23],.d [6,8,23],.d [8,23,34],.d [10,8,16]],.p 20 [.d [25,23,34],.d [8,23,30],.d [6,8,23],.d [10,8,34]]]],.p 15 [.p 2 [.p 20 [.d [8,7,16],.d [2,25,19],.d [7,30,4],.p 6 [.d [7,1],.d [1,7],.d [11,12],.d [2,7],.d [7,10]],.d [7,10,16]],.d [10,7,16,27],.p 32 [.d [27,5,16],.d [19,24,16],.d [22,1,16],.p 7 [.d [24,29],.d [12,11],.d [3,28],.d [11,17]],.d [28,16,25]],.p 20 [.d [8,6,7],.d [6,7,27],.p 7 [.d [12,24],.p 27 [.z,.z,.z,.z,.z],.d [3,12],.d [12,25],.d [12,25]],.d [6,7,27]],.p 20 [.d [8,7,30],.d [7,30,4],.p 6 [.d [16,7],.d [16,1],.d [11,29],.d [16,10]],.p 10 [.d [23,7],.d [15,28],.d [6,7],.d [0,7]]]],.p 28 [.p 23 [.d [20,0,1],.d [10,5,12],.d [10,5,9],.d [10,5,13]],.d [3,7,10,16],.p 10 [.d [2,32,25],.d [23,20,0],.d [5,6,12],.d [0,20,14],.p 5 [.d [32,27],.d [0,18],.d [1,12],.d [30,24],.d [15,14]]],.p 10 [.d [2,18,25],.d [23,32,20],.d [32,6,18],.d [32,0,20],.d [32,18,12]]],.p 11 [.p 6 [.d [1,20,19],.d [11,20,24],.p 2 [.d [16,19],.d [10,16],.d [7,16],.d [20,24]],.d [10,16,31],.p 12 [.d [29,25],.d [2,20],.p 7 [.z,.z,.z,.z],.d [17,25],.d [2,16],.d [22,25]]],.p 6 [.d [20,19,31],.d [1,2,25],.d [1,10,12],.d [1,16,25]],.d [1,20,21,34],.p 16 [.d [1,7,4],.d [2,1,25],.d [6,7,32],.p 20 [.d [8,1],.d [2,1],.d [7,1],.d [7,10]]],.p 16 [.p 1 [.d [28,23],.d [20,14],.d [6,26],.d [32,20],.d [5,20]],.d [2,21,1],.d [6,21,12],.d [20,21,1]]],.p 5 [.p 20 [.d [8,32,12],.d [2,7,22],.p 12 [.d [25,32],.d [7,4],.d [25,4],.d [2,25],.d [25,4]],.d [6,12,32],.d [10,12,24]],.d [20,0,18,24],.d [10,23,12,24],.p 1 [.d [23,28,20],.d [20,14,31],.d [6,26,19],.d [6,26,25],.d [32,20,22]],.p 20 [.d [8,12,14],.d [2,30,7],.p 12 [.d [25,14],.d [7,4],.d [30,4],.d [2,25],.d [22,25]],.d [30,6,14],.d [10,30,14]]],.p 20 [.p 8 [.d [3,25,16],.d [25,16,18],.p 25 [.d [13,0],.d [7,30],.d [0,12],.d [11,12]],.d [25,18,16]],.p 2 [.d [7,16,19],.d [10,7,16],.d [6,7,27],.p 12 [.d [7,4],.d [25,34],.d [7,30],.d [7,22]]],.p 12 [.p 30 [.d [25,13],.d [5,16],.d [12,29],.d [5,14],.d [26,29]],.d [25,7,4],.p 4 [.d [17,26],.d [16,9],.d [17,34],.d [8,17],.d [17,34]],.d [2,30,4],.p 30 [.d [25,4],.d [5,4],.d [5,4],.p 4 [.z,.z,.z,.z,.z]]],.p 6 [.d [1,12,19],.d [1,11,12],.p 11 [.d [12,21],.d [16,7],.d [16,25]],.p 2 [.d [24,12],.d [10,12],.d [16,27]],.d [10,12,31]],.p 10 [.d [2,32,34],.d [5,23,12],.p 6 [.d [1,12],.d [1,11],.d [11,12],.d [2,27]],.d [0,12,19]]]],.p 8 [.p 15 [.p 2 [.p 7 [.d [29,30],.d [2,20],.d [12,25],.d [3,28],.d [11,30],.d [17,24]],.d [10,7,16],.d [20,12,19],.d [6,7,27],.p 12 [.d [7,19],.d [25,29],.d [7,19],.d [7,19]]],.p 28 [.d [23,1,16],.d [3,7,10],.d [10,14,16],.d [10,18,16]],.p 11 [.d [6,24,30],.p 6 [.d [30,31],.d [1,2],.d [1,10],.d [20,1]],.d [1,29,21],.d [16,1,7],.d [16,25,1]],.p 5 [.p 32 [.d [2,10],.d [27,16],.d [1,27],.d [11,7],.d [28,19]],.d [0,16,18],.d [10,23,30],.d [1,30,29],.p 14 [.d [1,26],.d [22,4],.d [9,27],.d [32,16],.d [19,4],.d [28,19]]],.p 25 [.d [0,13,16],.d [7,30,19],.d [0,9,16],.d [11,30,19]]],.d [3,20,15,19,21],.d [20,13,15,19,26],.p 20 [.p 2 [.p 29 [.d [12,15],.d [7,24],.d [12,4],.d [20,12]],.d [10,12,27],.p 12 [.d [29,19],.d [7,4],.d [25,4],.d [2,25],.d [25,4]],.d [15,6,7],.d [15,7,19]],.p 15 [.d [2,7,30],.d [28,10,25],.d [11,30,19],.d [5,25,16],.d [30,19,34]],.p 4 [.d [16,15,19],.d [12,29,15],.d [6,15,9],.d [6,9,15],.d [6,14,15]],.p 29 [.d [2,4,25],.d [4,7,10],.d [12,10,34],.d [4,6,15]]],.d [20,15,18,19,22]]],.p 8 [.p 13 [.p 25 [.p 0 [.p 7 [.d [12,15],.d [2,21],.d [20,2],.d [3,12],.d [11,12],.d [17,15]],.d [30,7,18],.d [5,17,23],.p 17 [.d [4,7],.d [30,22],.d [3,13],.d [21,12],.d [7,27]],.p 25 [.d [11,17],.d [21,12]],.d [10,17,19]],.p 9 [.p 15 [.d [7,26],.d [28,5],.d [20,33],.d [11,26],.d [5,24],.d [25,26]],.d [17,4,15],.d [4,15,22],.d [14,21,15],.d [13,21,15],.d [19,21,15]],.p 0 [.p 11 [.d [17,1],.d [6,17],.d [16,17],.d [7,22],.d [1,17]],.d [30,11,18],.d [5,11,23],.p 21 [.d [11,4],.d [9,11],.d [16,31],.d [11,17]],.d [10,11,19]],.p 0 [.p 17 [.p 9 [.z,.z,.z,.z,.z],.d [30,12],.d [3,13],.d [7,22],.d [21,22]],.d [30,21,18],.d [5,21,23],.p 31 [.d [21,9],.d [26,14],.d [1,19],.p 13 [.z,.z,.z,.z],.d [6,10],.d [17,27]],.d [21,10,19]]],.p 8 [.d [30,15,21,29],.p 33 [.d [28,30,6],.d [20,18,21],.d [15,23,30],.d [15,29,30]],.p 30 [.d [18,0,15],.d [12,15,21],.p 20 [.d [12,15],.d [33,4],.d [4,15],.d [4,10]],.d [5,14,21],.d [16,22,15]]],.p 18 [.d [28,30,1,21],.p 0 [.d [23,15,17],.p 10 [.d [27,15],.d [5,28],.d [20,33],.d [15,6],.d [0,15],.d [20,15]],.p 23 [.d [28,33],.d [33,5],.d [5,9],.d [13,5]],.d [25,23,5],.d [23,5,21]],.d [30,23,15,21],.d [8,30,23,15],.d [28,30,21,32]],.p 30 [.p 18 [.d [0,28,1],.d [0,4,15],.d [8,0,15],.d [28,0,32]],.p 9 [.d [26,15,17],.d [21,12,15],.d [4,17,15],.d [14,17,34],.p 25 [.d [0,34],.d [0,11],.d [0,12]],.d [17,19,23]],.p 20 [.d [12,9,15],.d [33,4,10],.d [15,16,9],.p 10 [.d [2,4],.d [0,5],.d [5,28],.d [15,6],.d [0,15]]],.p 5 [.d [22,15,21],.d [0,23,14],.d [10,28,9],.p 15 [.d [26,32],.d [20,33],.d [11,26],.p 5 [],.d [25,1]],.p 9 [.d [26,24],.d [4,17],.d [4,22],.d [21,27],.d [0,25],.d [14,23]]],.p 16 [.p 4 [.d [12,9],.d [17,15],.d [34,14],.d [8,9],.d [18,9]],.d [26,11,29],.p 11 [.d [26,6],.d [26,7],.p 26 [.z,.z,.z,.z],.d [21,25]],.d [21,12,15],.d [20,21,6]]],.p 3 [.p 30 [.d [18,0,34],.p 34 [.d [7,22],.d [24,4],.d [17,4],.d [11,12],.d [25,24]],.d [20,17,24],.d [5,17,14],.d [16,17,15]],.p 28 [.d [18,23,1],.d [23,30,6],.d [30,7,10],.d [15,30,21],.d [18,15,17]]],.d [23,30,15,21,27]],.p 20 [.p 25 [.d [13,30,2,21],.d [2,17,18,26],.d [0,7,12,9],.p 7 [.d [11,12,18],.d [11,12,18],.d [3,2,11],.d [2,15,18],.d [11,2,17]],.p 7 [.d [12,21,18],.d [15,12,21],.d [3,2,21],.d [11,2,18],.d [2,17,18]]],.d [33,25,10,18,26],.p 15 [.d [2,7,30,4],.d [10,25,28,4],.p 11 [.d [25,4,6],.d [1,16,25],.d [16,1,25],.d [7,1,30],.d [1,30,4]],.d [5,25,4,24],.p 30 [.d [25,13,4],.p 5 [.d [0,32],.d [10,4],.d [0,1],.d [30,0]],.d [12,18,21],.d [5,18,21],.p 16 [.d [26,18],.d [11,4],.d [11,4],.d [2,12],.d [20,21]]]],.p 15 [.d [2,7,18,26],.d [10,16,25,28],.p 11 [.d [16,25,18],.d [1,25,29],.d [6,25,18],.d [16,6,7],.d [16,6,18]],.d [5,16,25,24],.p 16 [.p 4 [.d [12,6],.d [6,9],.d [34,6],.d [8,34],.d [34,14]],.d [11,26,18],.d [11,26,18],.d [2,21,12],.d [21,30,6]]],.d [10,25,18,26,29]],.p 13 [.p 20 [.p 30 [.d [18,2,5],.d [0,2,4],.d [20,0,12],.d [0,4,2],.d [0,4,2]],.d [33,30,10,21],.p 15 [.d [2,7,0],.d [10,28,21],.p 11 [.d [0,6],.d [1,16],.d [16,1],.d [7,1],.d [25,1]],.d [5,21,24],.p 25 [.d [7,12],.d [9,29],.d [11,0]]],.d [30,4,15,6],.p 30 [.p 4 [.d [16,10],.d [29,10],.d [10,18],.d [9,10],.d [10,14]],.d [0,4,15],.d [0,4,15],.d [16,0,15]]],.p 25 [.p 18 [.d [20,28,1],.d [30,0,7],.d [20,23,14],.d [8,4,23],.d [28,4,31]],.p 0 [.d [17,18,20],.d [30,9,15],.d [18,5,20],.d [18,20,9],.d [18,10,21]],.d [11,18,20,31],.p 18 [.d [20,21,28],.d [0,30,29],.d [20,21,23],.d [8,4,23],.d [28,4,31]]],.p 25 [.p 20 [.p 2 [.d [4,15],.d [29,9],.d [7,4],.d [33,4],.d [15,27],.d [12,15]],.d [33,7,4],.d [30,7,9],.d [4,7,6],.d [4,7,10]],.p 0 [.p 17 [.d [9,20],.d [30,12],.d [13,3],.d [4,7],.d [4,31]],.d [18,30,15],.d [5,20,23],.d [20,31,34],.d [10,21,19]],.p 9 [.p 21 [.d [11,20],.d [16,4],.d [0,11],.d [11,26]],.d [11,17,20],.d [11,20,14],.d [4,11,19],.d [4,11,19]],.p 9 [.p 20 [.d [7,12],.d [15,33],.d [30,31],.d [4,31],.d [4,10]],.p 21 [.d [4,26],.d [11,17],.d [34,0],.d [34,20]],.d [21,20,14],.d [4,19,27],.d [4,19,23]]],.p 3 [.p 25 [.p 20 [.d [34,2],.d [33,7],.d [30,7],.d [4,7],.d [4,7]],.d [0,9,20],.d [11,17,20],.d [17,20,24]],.p 25 [.d [20,28,21],.d [0,7,9],.d [7,28,4],.d [34,20,28]]],.p 25 [.p 17 [.d [0,20,22],.d [9,20,34],.d [30,22,23],.d [4,23,27],.d [4,7,23]],.p 0 [.d [17,20,23],.d [18,30,9],.d [5,9,20],.d [23,20,27],.d [23,10,21]],.d [11,20,23,27],.d [20,21,23,27]]],.p 33 [.p 13 [.p 20 [.d [28,30,2],.d [33,12,28],.d [4,15,0],.d [30,15,21],.d [30,6,15]],.d [25,18,20,31],.p 25 [.d [20,23,17],.d [0,12,28],.d [9,11,12],.d [9,12,28]],.d [3,25,20,23],.d [25,20,28,27]],.p 13 [.p 30 [.d [18,5,12],.p 0 [.d [10,21],.d [5,17],.d [10,17],.d [25,10],.d [17,22]],.d [20,0,4],.d [0,12,14],.p 0 [.d [12,10],.d [5,12],.d [10,12],.d [25,10],.d [12,21]]],.p 25 [.d [18,7,10],.d [0,12,9],.d [11,12,18],.d [15,12,18]],.p 25 [.d [7,9,10],.p 0 [.d [12,10],.d [18,30],.d [23,5],.d [10,12],.d [12,21]],.d [9,11,12],.d [15,9,12]],.p 3 [.d [25,10,24],.p 25 [.d [28,21],.d [28,0],.d [28,7],.d [15,34]]],.p 23 [.d [18,25,1],.p 25 [.d [0,7],.d [9,12],.d [0,11],.d [0,15]],.d [33,25,10],.p 25 [.d [9,10],.d [0,12],.d [9,10],.d [9,15]]]],.p 20 [.p 13 [.d [15,23,30],.d [25,18,31],.p 23 [.d [18,25],.d [25,10],.d [25,19],.d [13,25]],.d [3,23,25],.p 25 [.d [12,15],.d [0,7],.d [7,27],.d [7,27]]],.p 2 [.d [4,13,15],.d [4,10,13],.d [4,7,13],.d [15,4,6],.d [15,4,13]],.p 2 [.d [6,12,13],.d [6,12,13],.d [6,7,13],.d [15,12,13],.d [6,15,13]],.p 2 [.d [10,12,13],.d [29,13,15],.d [10,29,13],.d [6,15,12],.d [10,16,13]]],.d [20,13,15,19,21]],.p 13 [.p 18 [.d [20,28,0,1],.p 20 [.d [12,5,21],.d [33,5,21],.d [30,4,15],.d [15,16,22],.d [10,29,21]],.d [13,30,0,15],.p 30 [.d [0,4,15],.d [0,14,15],.d [4,20,0],.d [4,20,0]],.d [28,30,0,32]],.d [25,20,22,23,31],.p 18 [.d [25,20,23,1],.p 25 [.d [30,0,7],.d [30,15,21],.d [0,30,9],.d [0,30,9]],.p 25 [.p 4 [.d [12,9],.d [20,21],.d [12,21],.d [12,34],.d [30,9]],.d [0,4,15],.p 4 [.d [21,20],.d [12,9],.d [11,17],.d [34,20],.d [9,30]],.p 4 [.d [9,16],.d [12,21],.d [34,17],.d [21,20],.d [9,30]]],.d [25,28,20,22]],.d [3,18,25,20,22],.p 18 [.d [25,20,28,1],.d [23,25,30,27],.d [23,25,4,27],.d [23,25,20,22]]]],.p 15 [.p 2 [.p 7 [.p 24 [.d [11,19,20],.p 14 [.d [1,20],.d [4,22],.d [19,20],.d [5,20],.d [4,18],.d [24,28]],.d [15,19,32],.d [14,28,20]],.p 2 [.d [29,25,27],.d [33,32,34],.d [27,29,25],.d [16,32,25]],.p 12 [.d [20,17,19],.d [29,34,22],.d [8,33,34],.d [2,29,34],.d [29,34,22]],.d [3,20,28,34],.p 11 [.d [24,20,34],.p 6 [.d [28,33],.d [1,16],.d [2,19],.d [16,19],.d [19,25]],.d [16,29,25],.d [15,29,1],.p 21 [.d [16,29],.d [29,26],.d [29,31],.p 7 []]],.d [17,20,21,32]],.p 24 [.p 29 [.d [34,10,12],.d [11,10,27],.d [8,4,10],.p 25 [.d [8,20],.d [13,30],.d [7,27],.d [0,9],.d [11,27],.d [34,15]],.d [33,19,25]],.d [7,34,1,10],.d [32,19,34,20],.p 15 [.d [7,34,27],.d [33,5,7],.d [10,11,1],.d [10,7,27]],.d [7,14,34,10]],.p 24 [.p 7 [.d [29,32,17],.d [3,12,25],.p 11 [.d [24,12],.d [6,12],.d [16,29],.d [15,29],.d [21,29]],.d [32,12,21]],.p 11 [.d [29,16,32],.d [16,32,25],.d [7,34,6],.d [15,32,6],.d [21,32,34]],.p 19 [.d [1,6,34],.p 27 [.d [34,0],.d [32,34],.d [2,6],.d [13,12],.d [17,31]],.d [10,14,34],.d [9,12,23],.d [29,33,14]],.p 15 [.d [32,10,34],.d [10,32,33],.d [11,1,12],.p 32 [.d [27,12],.d [1,22],.d [7,11],.d [5,28]]],.p 32 [.d [5,27,34],.d [1,22,34],.d [7,11,14],.p 14 [.d [1,34],.d [22,34],.d [19,27],.d [5,34],.d [4,25]]]],.p 33 [.p 7 [.p 20 [.d [8,28],.d [33,15],.d [25,28],.d [16,25],.d [10,25]],.d [24,12,20],.d [3,24,20],.d [24,20,34],.d [24,17,20]],.p 15 [.d [28,5,25],.d [10,7,1],.p 10 [.d [7,0],.d [5,23],.d [5,23],.d [20,5]],.p 10 [.d [5,24],.d [23,24],.d [23,24],.d [20,23]]],.p 8 [.d [7,23,30],.d [20,7,13],.d [20,7,23],.d [20,7,18]],.p 20 [.d [8,7,19],.d [7,19,30],.d [6,7,23],.p 10 [.d [7,19],.d [15,23],.d [6,23],.d [23,0]]]],.p 7 [.p 20 [.d [8,27,6],.d [33,15,27],.d [25,27,29],.d [16,25,27],.d [10,25,27]],.d [24,12,20,27],.d [3,24,20,27],.d [24,20,27,34],.d [24,17,20,21]],.p 7 [.p 12 [.d [34,20,32],.p 7 [.d [3,29],.d [29,17],.d [29,32]],.d [29,17,25],.d [33,8,16],.d [29,22,25]],.p 24 [.d [6,32,34],.d [16,19,17],.d [15,32,16],.d [32,14,16]],.d [3,12,24,16],.d [12,24,16,25],.d [12,24,16,25]]],.p 28 [.p 1 [.d [5,20,31,34],.d [31,5,19,20],.p 6 [.d [28,33,11],.d [16,23,25],.d [11,2,5],.d [11,31,5],.d [11,10,18]],.d [24,10,18,25],.d [24,26,10,25],.p 15 [.d [11,33,5],.d [11,10,18],.d [5,11,24]]],.p 33 [.p 15 [.d [1,23,25],.d [23,6,25],.p 5 [.d [23,24],.d [18,24],.d [10,24],.d [1,23],.d [23,24]]],.p 2 [.p 10 [.d [2,32],.d [23,20],.d [5,20],.d [0,6],.d [5,6]],.d [20,24,27],.p 10 [.d [23,7],.d [5,7],.d [0,6],.d [20,5]],.d [10,24,27],.d [10,12,16]],.d [8,23,6,12],.p 23 [.d [20,0,24],.d [10,5,13],.d [10,5,9],.d [10,13,5]]],.p 3 [.p 7 [.d [13,5,17],.d [2,13,5],.d [12,13,20],.d [11,13,17],.d [13,20,21]]],.p 5 [.p 32 [.d [2,14,25],.d [24,10,27],.d [1,10,27],.d [7,10,11],.p 28 []],.d [18,0,20,34],.d [23,0,14,20],.p 1 [.p 10 [.d [32,2],.d [15,33],.d [6,25],.d [0,20],.d [31,25]],.d [6,14,26],.d [6,24,26],.d [32,22,20],.d [15,11,14]],.p 10 [.d [32,2,30],.d [15,33,30],.d [6,30,34],.d [0,20,19],.p 30 [.d [20,8],.d [0,13],.d [25,22],.d [20,25],.d [25,16]]],.p 15 [.d [33,24,25],.d [1,10,25],.p 10 [.d [24,20],.d [24,20],.d [0,24],.p 24 [.z,.z,.z,.z]]]],.p 18 [.p 24 [.d [2,0,29],.d [7,29,0],.d [1,34,0],.d [14,34,0],.p 15 [.d [33,5],.d [1,11],.d [5,20]]],.p 8 [.p 5 [.d [13,24],.d [23,32],.d [32,13],.d [32,13],.d [15,30]],.d [5,13,20],.d [33,5,13],.d [18,5,20]],.d [13,5,20,31],.p 5 [.d [14,10,25],.d [23,32,0],.d [32,26,20],.d [32,30,34],.p 15 [.d [33,14],.d [1,10],.d [10,14]]],.p 8 [.p 5 [.d [24,30],.d [23,32],.d [32,26],.d [14,10],.d [15,30]],.d [4,5,25],.d [33,5,25]]]],.p 33 [.p 28 [.d [10,1,18,25],.p 3 [.d [7,10,13]],.p 10 [.d [2,32,25],.d [5,6,25],.d [23,14,25],.d [23,0,6],.d [20,23,14]],.d [10,18,24,25]],.p 2 [.p 10 [.d [2,23,32],.d [5,19,25],.d [23,6,25],.d [23,0,29],.d [20,23,34]],.p 23 [.d [28,1,25],.d [10,5,25],.d [13,24,31],.p 19 [.d [1,9],.d [24,25],.d [9,27],.d [10,24],.d [33,24]],.p 13 [.d [0,24],.d [8,24],.d [9,24],.d [3,24]]],.p 10 [.d [20,5,7],.d [20,23,7],.d [20,23,0],.p 23 [.d [28,29],.d [7,13],.d [19,7],.d [13,7]]],.d [10,24,27,25],.d [10,12,16,24]],.p 8 [.p 20 [.d [2,7,30],.d [10,12,24],.p 6 [.d [10,12],.d [1,10],.d [11,10],.d [2,30],.d [16,24]],.p 12 [.d [4,30],.d [7,25],.d [17,29],.d [2,16],.d [30,22]]],.d [10,13,12,24],.d [10,25,4,24],.d [10,18,25,22]],.p 10 [.p 2 [.p 32 [.d [5,22],.d [19,24],.d [22,1],.d [7,11],.d [28,27]],.d [20,7,19],.d [6,32,25],.d [12,16,19]],.d [23,5,25,29],.p 6 [.d [1,25,29],.d [1,19,25],.d [11,19,31],.d [2,27,25],.d [16,20,19]],.p 0 [.d [27,24,25],.d [13,24,30],.d [5,25,18],.p 21 [.d [16,25],.d [25,26],.d [16,31],.d [31,7],.d [11,31]],.p 9 [.d [21,31],.d [17,4],.d [4,22],.d [19,27],.d [13,24],.d [19,23]]],.p 20 [.d [8,19,30],.p 2 [.d [29,25],.d [6,7],.d [19,7]],.d [19,25,4],.p 6 [.d [16,25],.d [19,1],.d [11,19],.d [2,25]]]]],.p 11 [.p 20 [.d [8,6,30,34],.p 2 [.d [24,25,6],.d [10,7,27],.p 33 [.d [28,25],.d [8,6],.d [6,7]],.p 7 [.d [24,25],.d [27,34],.d [3,25],.d [11,32],.d [25,12]],.p 6 [.d [33,28],.d [1,7],.d [11,29],.d [10,16],.d [20,7]]],.p 25 [.d [13,0,4],.d [7,30,4],.d [30,4,6],.d [11,30,4],.d [15,30,4]],.p 16 [.p 4 [.d [12,21],.p 21 [.z,.z,.z,.z,.z],.d [34,14],.d [8,34],.d [34,14]],.d [11,6,29],.p 11 [.d [7,32],.z],.p 2 [.d [24,12],.d [10,12],.d [33,25],.d [6,12]],.d [30,26,34]],.p 10 [.d [2,25,32],.d [5,6,25],.d [25,29,31],.d [6,0,34]]],.p 1 [.d [28,16,25,29],.d [6,24,25,26],.d [16,24,31,25],.d [6,24,22,25],.d [6,5,26,25]],.p 16 [.p 1 [.d [28,20,26],.d [20,24,31],.d [6,24,26],.d [20,24,26],.p 5 [.d [32,20],.d [18,20],.d [10,23],.d [14,20],.d [15,20]]],.p 21 [.d [1,2,9],.d [1,2,0],.d [1,2,17],.d [11,1,2]],.p 6 [.d [33,21,28],.p 21 [.d [24,26],.d [24,0],.d [31,7],.d [11,31]],.d [1,2,21],.d [1,10,21]],.d [20,21,1,24]],.p 1 [.p 28 [.d [33,6,7],.d [3,20,23],.d [7,23,32],.p 7 [.d [20,23],.d [24,34],.d [24,20],.d [24,20]]],.p 7 [.d [20,32,26],.d [24,34,26],.d [20,24,34],.d [3,28,20],.d [20,21,24]],.p 6 [.d [28,33,20],.d [2,31,34],.p 10 [.d [2,27],.d [23,32],.d [32,0],.d [32,7]],.d [16,31,7]],.p 7 [.p 20 [.d [8,30],.d [7,2],.d [25,29],.d [6,16],.d [10,25]],.d [24,34,22],.d [20,24,34],.d [3,28,20],.d [20,21,24]],.p 32 [.p 7 [.d [20,22],.d [24,34],.d [20,24],.d [3,28],.d [20,21]],.d [5,2,26],.d [5,7,19],.d [28,5,20]]],.p 21 [.d [16,1,24,4],.d [1,20,24,9],.d [1,20,24,0],.p 7 [.d [1,20,17],.d [24,34,1],.d [20,24,34],.d [3,20,24]]]],.p 5 [.p 20 [.d [8,32,30,34],.p 2 [.d [24,25,22],.d [10,7,22],.d [33,32,25],.d [32,25,6],.d [27,32,16]],.p 25 [.d [13,32,0],.d [7,30,4],.d [30,32,4],.d [11,30,4],.p 15 []],.p 16 [.d [4,21,32],.d [11,22,29],.p 11 [.d [21,24],.d [6,7],.d [6,32]],.p 2 [.d [24,12],.d [10,12],.d [33,32],.d [32,12]],.d [30,6,26]],.d [10,25,22,29]],.p 20 [.p 8 [.p 13 [.d [25,30],.d [18,0],.d [0,26],.d [3,0],.d [0,34]],.d [18,0,29],.d [33,18,0],.p 22 [.d [27,34],.d [0,4],.d [30,12],.d [32,0],.d [12,0]]],.d [2,7,30,18],.p 25 [.d [30,13,4],.d [7,0,12],.p 4 [.d [16,9],.d [12,9],.d [17,18],.d [34,22],.d [8,9],.p 9 [.z,.z,.z,.z]],.d [0,11,4],.p 15 []],.d [30,6,18,34],.d [10,30,18,29]],.p 10 [.d [32,0,2,34],.d [0,20,23,34],.p 20 [.d [8,30,19],.p 2 [.d [24,25],.d [33,7],.d [27,6],.d [7,16]],.d [30,4,19],.p 6 [.d [33,28],.d [1,16],.d [1,11],.d [11,19],.d [2,27]],.p 10 []],.p 0 [.d [27,22,25],.d [13,30,29],.d [21,23,29],.p 9 [.d [21,31],.d [17,4],.d [22,4],.d [27,14],.d [13,29],.d [19,34]]]],.p 1 [.d [28,20,26,34],.d [20,14,31,34],.d [20,26,19,34],.d [11,24,20,26],.d [32,20,22,34]],.p 20 [.p 8 [.p 13 [.d [30,0],.d [23,26],.d [18,26],.d [3,18],.d [18,26]],.p 4 [.d [26,29],.d [12,14],.d [29,9],.d [34,22],.d [20,30],.d [18,34]],.d [33,12,14],.d [18,22,34]],.d [30,2,7,14],.p 25 [.d [30,0,13],.d [7,12,14],.p 0 [.d [17,14],.d [21,14],.d [10,4]],.p 11 [.d [1,24],.d [6,21],.d [16,14],.d [7,32]],.p 15 []],.d [30,6,14,34],.d [10,30,14,29]]],.p 20 [.p 8 [.d [25,24,18,26],.p 25 [.d [13,24,0],.p 7 [.d [34,30],.d [20,24],.d [3,24],.d [11,12],.d [24,12]],.d [0,24,4],.p 11 [.d [1,21],.d [24,6],.d [16,24],.d [7,30]]],.p 33 [.d [25,28,6],.d [25,2,23],.p 25 [.d [13,24],.d [7,30],.d [0,12],.d [11,12]]],.d [25,18,24,22]],.p 2 [.p 7 [.p 24 [.d [11,1],.d [34,32],.d [28,34]],.d [25,29,17],.d [3,28,12],.d [11,12,32],.d [12,21,19]],.d [10,24,12,27],.p 33 [.p 24 [.d [28,34],.d [7,1],.d [7,6],.d [7,6]],.d [8,24,23],.d [24,12,23]],.p 24 [.d [34,27,6],.d [7,1,27],.d [7,6,27],.d [7,6,14]],.p 24 [.p 34 [.d [12,16],.d [29,9],.p 11 [.z,.z,.z,.z],.d [16,9]],.d [7,1,16],.d [7,16,19],.d [7,14,16]]],.p 24 [.d [2,30,4,19],.p 7 [.p 25 [.d [34,0],.d [30,34],.d [11,30]],.d [3,28,34],.d [11,30,32],.p 34 [.d [12,21],.d [29,21],.d [11,4],.d [4,17]]],.d [11,1,30,4],.d [19,30,32,4],.p 28 [.d [1,30,4],.d [33,6,14],.d [3,7,14],.p 32 [.d [5,4],.d [2,10],.d [1,18],.d [7,11]]]],.p 16 [.p 4 [.d [34,12,6],.d [34,6,17],.d [9,24,22],.d [8,21,24],.d [14,21,6]],.p 11 [.p 6 [.d [33,28],.d [19,31],.d [1,2],.d [1,10]],.d [16,21,24],.p 7 [.d [34,32],.d [24,25],.d [3,24],.d [21,24]],.d [21,25,24]],.p 11 [.d [21,34,1],.d [6,7,32],.d [25,6,24]],.p 2 [.p 6 [.d [33,28],.d [1,12],.d [11,24],.d [2,12],.d [10,12]],.d [10,24,12],.p 33 [.d [24,12],.d [8,6],.d [6,12]],.d [24,12,27]],.p 30 [.d [25,6,13],.d [5,6,18],.p 12 [.d [34,6],.d [25,7],.d [8,33],.d [6,17]],.d [5,6,14]]],.p 10 [.p 2 [.p 32 [.d [5,19],.d [24,27],.d [1,22],.d [7,11],.d [28,19]],.d [33,24,27],.p 24 [.d [7,34],.d [11,1],.d [6,14],.d [6,32]],.d [16,24,12]],.p 5 [.d [32,27,29],.d [30,24,18],.d [0,1,29],.d [30,24,23]],.p 6 [.d [33,28,31],.p 1 [.d [28,23],.d [31,24],.d [6,19],.d [24,22],.d [5,24]],.p 1 [.d [28,11],.d [11,14],.d [11,31],.d [5,11]],.d [11,24,31],.p 2 [.d [19,31],.d [33,24],.d [16,24]]],.p 0 [.p 24 [.d [2,17],.d [7,34],.d [6,17],.d [29,32],.d [19,28]],.d [25,30,13],.d [5,24,18],.p 21 [.d [16,4],.d [24,26],.d [16,31],.d [7,31],.d [25,11]],.d [25,24,9]]]]],.p 28 [.p 1 [.p 7 [.d [24,34,18,20],.d [2,14,25,26],.d [2,15,14,26],.d [12,15,14,23],.d [11,20,32,23],.d [15,17,21,14]],.p 31 [.d [21,6,9,15],.d [13,6,7,19],.d [21,18,23,15],.p 18 [.p 0 [.d [23,7],.d [13,5],.d [25,19],.d [23,5],.d [23,25]],.d [8,13,26],.d [14,23,7],.d [8,23,7],.d [28,7,19]],.d [6,18,7,19]],.p 6 [.p 28 [.d [33,11,24],.d [33,11,14],.d [24,33,11]],.d [16,23,24,25],.d [11,23,24,20],.d [11,31,24,10],.p 11 [.d [21,23,24],.d [16,23,24],.d [1,16,7],.d [16,7,23]]],.p 7 [.d [24,34,18,20],.p 2 [.d [24,29,18],.d [32,10,25],.p 7 [.d [17,18],.d [32,11],.d [12,21]],.d [33,18,25],.d [6,27,18],.d [12,16,23]],.p 2 [.d [24,29,18],.d [15,12,18],.d [32,33,25],.d [6,32,15],.d [32,15,16]],.d [12,15,32,23],.p 11 [.d [6,15,29],.d [16,34,18],.d [1,20,18],.d [15,21,18]],.d [32,15,17,21]],.p 26 [.d [16,4,5,7],.d [21,5,9,20],.d [8,13,5,7],.p 18 [.d [22,7,23],.d [31,13,5],.d [4,5,7],.d [8,5,7],.d [28,22,7]],.p 16 [.d [6,11,18],.d [11,18,34],.d [12,18,15],.d [6,18,7]]],.p 11 [.p 6 [.d [28,33,16],.d [16,23,7],.d [31,16,7],.p 23 [.d [5,7],.d [31,13],.d [33,2],.d [18,19],.d [13,27]]],.p 16 [.d [26,34,20],.d [21,34,2],.d [6,21,34],.d [26,20,34]],.p 32 [.d [5,22,20],.d [27,10,18],.d [7,15,18],.d [24,18,20],.p 28 [.d [6,33],.d [15,23],.d [24,14]]],.p 21 [.d [16,7,4],.d [26,31,7],.d [31,7,0],.d [17,18,20]]]],.p 33 [.p 23 [.p 0 [.d [5,6,7],.d [13,5,6],.d [18,25,6],.d [5,21,6],.d [5,6,7],.d [10,25,19]],.p 10 [.d [13,2,31],.d [28,15,13],.p 13 [.d [0,7],.d [8,7],.d [18,25],.p 3 [],.d [23,18]],.d [0,6,7],.d [20,13,31]],.p 33 [.d [8,10,7],.p 10 [.d [6,7],.d [28,15],.d [2,31],.d [0,2],.d [20,19]]],.p 10 [.p 2 [.d [24,9],.d [15,19],.d [20,19],.d [7,19],.d [7,6]],.d [28,15,6],.p 31 [.d [21,19],.d [1,9],.d [1,9],.d [21,0],.d [9,7]],.d [0,6,7],.p 20 [.d [8,6],.d [2,25],.d [6,7],.d [7,16]]],.p 13 [.d [0,6,7],.d [8,10,7],.d [9,10,7],.p 3 []]],.p 15 [.p 20 [.d [8,6,30],.p 2 [.d [7,6],.d [7,10],.d [7,27],.d [7,6]],.d [25,4,6],.d [16,25,32],.d [6,25,32]],.d [28,2,5,25],.p 1 [.d [2,11,14],.d [2,11,31],.p 2 [.d [7,19],.d [10,24],.d [24,12],.d [6,7],.d [7,20]],.d [6,7,22],.d [6,5,7]],.p 2 [.d [5,7,6],.d [10,24,25],.d [24,5,12],.d [7,20,5],.d [7,20,5]],.p 2 [.p 24 [.d [20,19],.d [1,7],.d [7,34],.d [28,7]],.d [10,7,27],.p 34 [.d [7,24],.p 29 [.z,.z,.z,.z],.d [4,12],.d [11,12],.d [9,12]],.d [7,20,27],.p 7 [.d [24,20],.d [20,34],.d [11,12],.d [12,20]]]],.d [8,23,15,6,12],.p 23 [.p 10 [.p 2 [.d [15,20],.d [19,20],.d [15,12],.d [7,15],.d [7,15]],.d [28,20,0],.d [15,20,0],.p 15 [.d [2,5],.d [1,7],.d [6,7],.d [5,6]],.d [15,0,6]],.d [13,15,20,19],.p 15 [.p 2 [.d [19,20],.d [10,9],.d [7,6],.d [20,27],.d [12,20]],.d [28,10,5],.d [1,7,9],.d [5,7,6],.d [7,6,9]],.d [13,15,19,20]]],.p 5 [.p 7 [.d [24,34,10,22],.p 15 [.d [33,22,25],.d [1,10,25],.d [5,24,20],.d [34,10,22]],.p 2 [.d [24,29,22],.p 12 [.d [29,34],.d [7,22],.d [17,25],.d [33,8],.d [2,16],.d [25,26]],.d [33,23,32],.d [32,6,12],.d [27,32,10]],.p 12 [.d [34,20,32],.p 20 [.d [8,25],.d [15,33],.d [4,10],.d [30,6],.d [29,30]],.d [33,8,17],.d [2,16,17],.d [17,20,32]],.p 11 [.d [24,1,20],.d [6,25,29],.d [16,34,10],.d [15,1,27],.d [21,20,22]],.d [32,17,20,21]],.p 18 [.d [8,13,7,10],.p 13 [.d [23,7,31],.d [23,25,31],.p 3 [],.d [0,30,7]],.p 0 [.d [22,27,7],.d [13,4,7],.d [5,23,25],.d [10,21,30],.d [10,30,7],.d [25,4,19]],.d [8,22,7,10],.d [28,32,0,20]],.p 23 [.p 18 [.d [8,0,7],.d [13,4,7],.d [8,13,22],.d [28,13,32]],.p 33 [.p 10 [.d [15,0],.d [15,0],.d [15,19],.d [0,15]],.d [8,0,2],.p 0 [.d [20,22],.d [13,20],.d [20,21],.d [20,9],.d [10,25]]],.p 0 [.d [22,27,7],.d [13,30,7],.d [21,19,20],.p 7 [.d [24,34],.d [15,2],.p 2 [.z,.z,.z,.z],.d [25,12],.d [32,11],.d [17,21]],.d [10,25,9]],.p 13 [.d [27,30,7],.d [18,0,7],.d [0,34,20],.p 3 []]],.p 1 [.p 10 [.d [27,32,20],.d [33,15,14],.d [6,7,14],.d [0,20,14],.d [31,7,14]],.d [6,26,7,19],.d [6,24,26,25],.p 10 [.d [22,2,25],.d [33,15,22],.d [6,31,32],.d [0,32,20],.d [32,22,25]],.p 11 [.d [6,15,26],.p 15 [.d [16,32],.d [33,16],.d [5,10],.d [10,16]],.p 15 [.d [7,10],.d [32,33],.d [5,32],.d [32,34]],.p 15 [.d [32,21],.d [33,7],.d [5,7],.d [7,10]]]],.p 10 [.p 27 [.d [0,22,2],.d [30,32,9],.d [6,14,30],.d [23,14,30],.d [2,14,17]],.d [33,15,30,14],.d [6,30,7,14],.p 0 [.d [27,20,22],.d [13,20,14],.d [30,21,14],.d [30,7,9]],.p 30 [.d [20,8,14],.d [0,13,7],.d [25,22,29],.d [20,25,4],.d [25,16,14]]],.p 15 [.p 10 [.d [24,27,20],.d [15,33,32],.d [32,2,25],.d [0,32,2],.d [32,2,25]],.p 33 [.d [23,2,25],.p 8 [.d [20,24],.d [18,7],.d [7,4],.d [18,7]],.p 7 [.d [34,19],.d [2,20],.d [12,24],.d [24,25],.d [24,17]]],.p 1 [.d [10,7,14],.p 10 [.d [32,2],.d [7,19],.d [0,6],.d [6,31]],.p 6 [.d [11,10],.d [10,7],.d [31,7],.d [10,16]],.d [10,11,24]],.p 10 [.d [32,2,34],.p 6 [.d [1,7],.d [1,11],.d [11,24],.d [2,27],.d [16,24]],.d [0,7,19],.p 7 [.z,.d [20,2],.d [24,25],.d [32,11],.d [24,34]]]]],.p 15 [.p 24 [.p 14 [.p 1 [.d [6,25],.d [24,6],.d [19,31],.d [5,19],.d [15,11]],.d [4,19,22],.d [9,20,27],.p 24 [.d [7,34],.d [1,29],.d [15,5]],.d [19,5,20],.d [19,4,18]],.p 7 [.d [29,14,25],.d [2,20,34],.d [2,11,20],.d [2,17,20]],.p 1 [.d [2,11,26],.d [2,11,14],.d [6,14,25],.d [6,5,26],.d [15,6,14]],.p 2 [.d [32,10,25],.p 7 [.d [19,17],.d [32,11],.d [12,19]],.d [33,23,25],.d [6,27,25],.d [12,16,19]],.p 15 [.d [33,5,25],.d [1,11,2],.d [34,2,5]]],.p 33 [.d [23,2,14,25],.d [8,7,10,14],.p 7 [.d [10,34,14],.d [2,20,14],.d [12,24,10],.d [24,10,25],.d [24,10,17]]],.p 1 [.p 7 [.d [11,20,26],.d [24,12,31],.d [20,24,12],.d [20,24,26],.d [11,20,17]],.p 6 [.d [1,7,14],.d [24,16,31],.d [11,24,20],.d [11,10,24],.d [11,24,31]],.p 6 [.d [11,14,20],.d [2,14,25],.d [10,31,7],.d [16,7,14]],.d [11,24,20,22],.d [11,24,20,26]],.p 5 [.p 7 [.d [24,20,34],.d [2,14,25],.d [20,12,32],.d [11,20,14],.d [20,32,17]],.p 7 [.d [24,18,20],.d [2,18,0],.d [20,12,18],.d [11,20,32],.d [20,17,18]],.d [10,23,7,14],.p 1 [.p 7 [.d [24,20],.d [2,25],.d [20,12],.d [11,20],.d [20,17]],.d [6,7,14],.d [24,6,26],.d [32,20,22]],.p 7 [.d [24,20,34],.p 2 [.d [24,29],.d [10,32],.d [33,23],.d [27,6],.d [16,25]],.p 20 [.d [8,25],.p 12 [.z,.z,.z,.z,.z],.d [30,6],.d [10,30]],.d [11,20,32],.d [20,17,21]]],.p 24 [.p 2 [.d [10,7,14],.p 34 [.d [24,7],.d [4,19],.d [29,12],.d [11,12],.d [29,9]],.d [33,7,20],.d [7,20,27],.d [7,20,14]],.p 20 [.d [8,25,14],.d [7,2,29],.p 29 [.d [34,12],.d [11,4],.d [8,30],.d [20,4],.d [33,4]],.p 6 [.d [1,16],.d [24,1],.d [11,14],.d [2,29],.d [10,16]],.p 10 [.d [2,32],.d [5,23],.d [6,14],.d [0,19]]],.p 1 [.d [7,34,6],.d [7,34,14],.d [6,7,34],.d [5,6,7]],.p 7 [.d [2,34,19],.d [20,34,19],.d [11,20,19],.d [20,32,34]]]],.p 15 [.p 18 [.p 5 [.d [32,0,20],.d [23,10,25],.d [0,1,2],.d [0,14,2],.d [15,24,0]],.d [8,13,2,26],.p 13 [.d [23,30,31],.d [23,25,31],.p 3 [],.d [25,2,31]],.p 14 [.d [1,2,4],.d [2,9,22],.d [4,2,25],.d [24,32,4],.d [5,4,2]],.p 8 [.p 30 [.d [13,25],.d [2,17],.d [20,4],.d [5,14],.d [16,22]],.d [4,25,2],.d [33,25,22]]],.p 33 [.p 23 [.d [2,5,25],.d [10,7,13],.d [10,18,7],.d [10,13,7]],.p 8 [.d [20,18,32],.d [7,10,13],.d [18,7,10],.d [7,10,22]],.p 7 [.d [24,10,18],.d [2,20,18],.d [12,10,18],.d [10,11,18],.d [32,17,18]]],.p 1 [.p 7 [.d [24,18,20],.d [2,11,14],.d [20,11,12],.d [20,14,26],.d [11,20,32]],.d [6,7,18,19],.d [6,24,18,25],.p 11 [.d [6,7,18],.d [16,7,18],.d [32,18,20],.p 7 [.d [24,21],.d [21,2],.d [20,21],.d [20,17]]],.d [11,5,20,26]],.p 24 [.d [2,5,19,25],.p 5 [.d [18,20,34],.d [32,20,34],.d [10,18,34],.d [1,18,20],.d [18,32,20]],.p 1 [.d [7,5,6],.d [7,5,19],.d [6,7,5],.d [6,7,18]],.p 7 [.d [2,5,19],.d [20,5,12],.d [11,32,20],.d [20,5,17]]],.p 7 [.p 24 [.d [2,18,19],.d [1,11,18],.p 14 [.d [1,18],.d [18,19],.d [9,18],.d [5,19],.d [19,4]]],.p 34 [.p 2 [.d [24,18],.d [10,18],.d [33,23],.d [29,32],.d [12,29]],.d [2,4,17],.d [11,2,18],.d [2,9,13]],.d [20,34,18,32],.p 11 [.d [24,1,20],.d [6,34,18],.p 16 [.d [20,18],.d [2,12],.d [6,21],.d [20,21]],.d [25,34,21]],.d [20,32,34,18]]]],.p 13 [.p 0 [.p 15 [.p 7 [.d [24,34,20],.p 12 [.d [34,29],.d [7,25],.d [17,32],.d [8,33],.d [2,16],.d [30,27]],.d [17,25,2],.d [2,11,20],.d [17,2,20]],.p 28 [.d [1,10,18],.d [33,5,6],.d [24,10,22],.d [18,32,20]],.p 33 [.d [28,10,22],.d [2,23,22],.d [8,10,12],.p 10 [.d [2,32],.d [0,23],.d [6,22],.d [0,27],.d [20,19]]],.p 11 [.d [20,24,22],.d [1,16,27],.d [16,1,34],.d [7,1,27],.d [21,25,1]],.p 5 [.p 20 [.d [8,25],.d [7,2],.d [24,4],.d [30,24],.d [10,30]],.d [0,20,22],.d [0,20,22],.d [1,20,27],.d [20,22,24]],.p 25 [.d [8,34,27],.d [7,30,27],.d [0,20,34],.d [11,20,22]]],.p 17 [.d [34,5,18,20],.d [25,7,5,18],.d [30,12,15,18],.d [7,21,5,18],.p 27 [.d [22,15,31],.d [5,32,20],.d [5,9,18],.d [2,5,6],.d [13,5,20]]],.p 5 [.p 17 [.d [22,27,34],.d [25,7,22],.d [12,27,15],.d [7,22,30],.d [22,30,10]],.p 28 [.d [17,18,1],.d [33,17,6],.d [23,17,24],.d [18,17,32]],.p 10 [.d [27,15,30],.d [33,17,1],.d [15,17,20],.d [0,15,17],.d [15,17,23]],.d [10,17,14,23],.d [30,10,24,23]],.p 17 [.p 21 [.d [16,9,15],.d [4,26,15],.d [16,4,31],.d [17,34,20],.d [11,25,4]],.p 25 [.d [8,7,31],.d [0,30,7],.d [30,7,31],.p 21 [.d [30,34],.d [9,30],.d [11,30],.d [17,34]]],.p 12 [.d [34,4,31],.d [7,22,31],.d [8,33,21],.d [2,16,22],.p 20 [.d [8,25],.d [33,10],.d [30,4],.d [16,15],.d [10,21]]],.p 7 [.d [30,34,24],.d [30,2,31],.d [12,30,15],.d [30,11,32]],.d [21,30,27,15]],.p 25 [.p 8 [.d [13,17,15],.d [17,15,29],.p 33 [.d [28,17],.d [20,17],.d [23,15],.d [15,17]],.d [18,17,15]],.p 30 [.d [17,20,22],.p 7 [.d [12,24],.d [12,9],.d [20,2],.d [12,11],.d [17,12]],.d [5,20,9],.p 20 [.d [16,9],.d [7,12],.d [7,12],.d [7,10]]],.p 17 [.d [21,30,15],.d [21,12,15],.d [30,7,9],.d [21,30,27]],.p 17 [.p 30 [.d [17,12],.z,.d [5,20],.d [20,4]],.d [34,20,22],.d [21,30,7],.d [30,34,27]]],.p 10 [.p 17 [.d [9,30,2],.d [25,7,27],.d [12,27,15],.d [7,21,30],.d [30,31,2]],.d [5,28,17,19],.p 33 [.d [28,17,6],.d [23,2,17],.d [8,17,19],.p 17 [.d [9,30],.d [25,7],.p 12 [.z,.z,.z,.z],.d [7,21],.d [27,30]]],.d [15,17,20,19],.p 15 [.d [2,17,32],.d [11,17,19],.d [5,17,24],.d [25,34,19]]]],.p 8 [.p 30 [.p 0 [.p 5 [.d [15,26],.d [0,22],.d [28,10],.d [15,22],.d [30,15],.d [22,24]],.d [17,10,23],.p 5 [.d [17,15],.d [28,10],.d [15,17],.d [30,15],.d [17,24]],.d [25,5,9],.d [5,17,19]],.p 18 [.d [28,1,12],.d [13,12,15],.p 4 [.d [16,14],.d [26,34],.d [17,34],.d [9,12],.d [30,20],.d [8,14]],.d [8,15,26],.p 28 [.d [23,22],.d [5,12],.d [14,15]]],.d [20,17,18,26],.p 5 [.d [17,18,15],.d [0,18,15],.d [28,10,17],.d [15,17,18],.d [17,18,24]],.d [16,17,18,15]],.p 25 [.p 7 [.d [20,24,34],.d [20,18,26],.d [2,15,4],.d [20,11,12],.d [17,20,21]],.p 0 [.d [20,9,18],.d [17,20,5],.d [17,5,18],.d [17,18,20],.d [17,10,18]],.d [11,17,20,18],.d [17,20,18,26]],.p 25 [.d [33,7,18,26],.d [33,0,12,9],.d [33,11,12,18],.p 33 [.d [28,12,6],.d [15,12,18],.d [20,17,23],.d [20,17,18]]],.p 25 [.p 7 [.p 12 [.d [4,24],.d [7,29],.d [17,20],.d [20,34],.d [20,34]],.p 12 [.d [29,34],.d [7,22],.d [17,20],.d [20,22],.d [2,20]],.d [2,15,22],.d [12,20,11],.d [12,20,21]],.p 0 [.p 20 [.d [7,12],.d [33,9],.d [30,4],.d [15,16],.d [10,29]],.d [17,18,20],.d [17,5,20],.d [17,20,26],.d [17,10,19]],.d [11,17,20,26],.p 17 [.d [0,20,34],.p 4 [.d [21,20],.d [34,12],.d [20,26],.d [9,22],.d [9,18]],.p 12 [.d [4,29],.d [34,30],.d [34,20],.d [22,34]],.d [7,21,22],.d [22,34,20]]]],.p 18 [.p 28 [.p 23 [.d [33,0,1],.d [25,1,2],.d [33,25,1],.d [13,33,25]],.p 25 [.d [8,30,1],.d [7,1,10],.d [0,20,1],.d [11,17,20],.p 15 [.d [7,1],.d [33,17],.d [11,20],.d [20,1]]],.p 15 [.p 7 [.d [25,1],.d [24,25],.d [24,12],.d [24,25],.d [24,25]],.d [33,10,24],.d [11,20,14],.d [1,20,17],.d [24,20,17]],.p 18 [.d [0,15,30],.d [14,15,17],.d [8,15,17]]],.p 0 [.d [23,25,22,31],.p 17 [.d [25,4,10],.d [7,30,10],.d [25,12,10],.d [7,25,10],.p 25 [.d [8,27],.d [0,30],.d [30,21],.d [30,34]]],.d [23,5,17,20],.d [23,5,17,20],.d [23,25,5,31]],.p 23 [.d [28,33,25,4],.p 0 [.d [5,25,4],.d [5,17,20],.d [5,17,20],.d [25,5,31]],.d [33,25,2,4],.p 25 [.d [8,30,9],.d [7,4,19],.d [0,20,14],.d [9,11,20],.p 9 [.d [21,20],.d [20,31],.d [17,34],.d [4,17],.d [13,4]]],.d [13,25,4,27]],.p 8 [.d [30,23,15,31],.d [25,4,23,31],.d [25,33,22,31]],.p 28 [.d [33,25,6,32],.d [23,25,31,32],.d [23,14,15,17]]],.p 25 [.p 8 [.p 30 [.d [18,0,34],.p 34 [.d [7,24],.d [9,15],.d [17,29],.d [4,29],.d [25,4]],.p 20 [.d [7,9],.d [33,17],.d [15,16],.d [10,17]],.p 4 [.d [5,16],.d [5,12],.d [5,29],.d [34,17],.d [18,34]],.p 4 [.d [17,15],.d [16,26],.d [16,26],.d [34,17],.d [18,34]]],.p 33 [.d [28,30,34],.p 20 [.d [7,30],.d [4,10],.d [30,6],.d [30,29]],.d [23,15,30],.d [15,29,30]],.p 18 [.d [28,30,34],.p 0 [.d [34,5],.d [23,17],.d [5,17],.d [25,5],.d [5,9]],.p 30 [.d [4,15],.d [20,17],.d [4,5],.d [4,15]],.d [28,30,34]]],.p 7 [.p 20 [.d [7,24,9],.d [33,24,9],.d [30,15,4],.d [12,15,6],.d [10,12,24]],.p 34 [.d [20,9,32],.d [17,4,2],.d [9,11,12],.d [25,15,12]],.p 34 [.d [12,15,29],.d [17,2,4],.d [2,9,11],.p 25 [.d [0,2],.d [9,11]]],.p 20 [.d [33,34,32],.d [15,30,32],.d [15,12,32],.d [15,12,32]],.p 17 [.d [20,34,0],.d [20,12,21],.d [34,20,9],.d [34,20,9]]],.p 0 [.p 20 [.d [7,12,27],.d [33,34,10],.d [30,15,4],.d [15,16,22],.d [10,34,22]],.d [17,18,20,5],.d [17,5,20,23],.p 17 [.p 9 [.d [20,26],.d [21,31],.d [21,31],.d [21,23]],.d [30,34,22],.p 7 [.d [20,24],.d [34,20],.d [34,2],.d [34,20]],.d [21,20,27]],.p 17 [.p 9 [.d [21,31],.d [10,22],.d [4,10],.d [23,4]],.d [30,34,10],.d [7,21,10],.d [31,34,20]]],.p 9 [.d [11,17,20,26],.p 21 [.d [26,11,20],.p 34 [.d [7,16],.d [16,15],.p 25 []],.d [0,11,31],.d [17,7,4]],.d [17,34,20,14],.d [17,34,14,20],.d [17,34,19,20]],.p 9 [.p 21 [.p 16 [.d [11,17],.d [21,11],.d [12,31],.d [6,17],.d [26,20]],.d [34,11,26],.d [0,26,20],.p 7 [.d [34,26],.d [15,26],.d [26,2],.d [11,20]]],.p 34 [.d [7,24,4],.p 12 [.d [7,29],.d [17,20],.d [8,20],.d [20,2],.d [20,26]],.d [21,11,20]],.p 17 [.d [0,4,27],.p 30 [.d [0,18],.d [12,14],.d [4,20],.d [4,20]],.d [21,7,22],.d [22,31,4]],.p 17 [.d [0,14,20],.d [22,30,19],.d [21,7,14],.p 31 [.d [26,20],.d [14,1],.d [21,0],.d [14,6]]],.d [17,19,20,23]]],.p 23 [.p 18 [.d [28,0,30,1],.d [28,25,1,4],.d [8,28,1,17],.p 25 [.d [8,30,1],.d [7,1,27],.d [0,9,20],.d [11,17,20],.d [34,20,1]]],.p 28 [.d [33,25,5,6],.d [33,24,25,27],.d [18,33,25,6]],.p 0 [.p 25 [.d [8,30,10],.d [17,20,5],.d [0,9,20],.d [11,20,5],.d [34,20,5]],.p 18 [.d [17,10,14],.d [8,17,10],.d [28,17,20]],.p 5 [.p 17 [.d [34,9],.d [7,22],.d [25,12],.d [7,22],.d [27,21]],.d [28,27,21],.d [27,1,21],.d [27,30,15],.d [27,21,24]],.p 5 [.p 9 [.d [21,31],.d [34,22],.d [17,4],.d [27,22],.d [23,17]],.d [28,27,20],.d [27,1,20],.d [27,30,15],.d [27,24,20]],.p 25 [.d [8,30,27],.d [5,7,19],.d [17,5,11],.d [17,5,20]]],.p 33 [.p 10 [.p 25 [.d [8,20],.p 7 [.z,.z,.z,.z,.z],.d [0,9],.d [11,17],.d [15,34]],.d [28,15,27],.d [2,25,31],.p 0 [.d [2,25],.d [18,5],.d [27,21],.p 27 [.z,.z,.z,.z]],.d [20,27,29]],.d [8,15,12,27],.d [15,20,17,19]],.p 9 [.p 21 [.d [16,25,31],.d [16,34,31],.d [0,26,15],.d [26,7,19],.d [11,26,17]],.p 34 [.d [7,24,4],.d [25,29,27],.d [21,15,19],.p 4 [.d [21,16],.d [9,20],.d [30,19],.d [8,29],.d [18,14]]],.d [4,17,15,19],.p 14 [.d [26,31,25],.d [19,17,15],.d [5,17,20],.d [18,4,17],.d [28,24,17]],.p 0 [.d [19,22,15],.d [18,17,5],.d [17,19,15],.p 17 [.d [25,27],.d [22,30],.d [21,7],.d [31,15]]]]]]]
theorem checkRoot0 : check rows masks syndrome logical 7 34635784 21 1 tree0 = true := by
  decide +kernel
private def tree1 : Tree := .p 4 [.p 16 [.p 3 [.p 8 [.p 20 [.p 2 [.d [7,19],.d [7,10],.d [32,12],.d [7,15],.d [7,15],.d [16,7]],.p 10 [.d [2,21],.d [0,23],.d [15,21],.d [6,21],.d [0,19],.d [20,21]],.d [16,15,33],.d [10,33,21]],.p 3 [.d [25,26,28],.d [25,33,24],.d [25,28,26],.d [25,33,26]],.p 13 [.d [21,15,18],.d [25,30,23],.d [25,30,33],.d [3,25,30],.d [25,30,23]],.d [4,21,30,15],.p 21 [.p 25 [.d [13,0],.d [30,7],.d [30,15],.d [21,30],.d [30,9]],.p 16 [.d [26,25],.d [26,11],.d [20,26],.d [11,12]],.p 26 [.d [25,1],.d [31,25],.d [31,25],.d [16,31]],.p 26 [.d [31,25],.d [1,25],.d [25,22],.d [16,25]],.p 26 [.d [31,11],.d [1,30],.d [11,30],.d [16,15]]],.d [18,21,33,22]],.p 20 [.p 25 [.d [30,11,13],.p 7 [.d [11,12],.d [15,2],.d [20,2],.d [3,12],.d [12,28],.d [11,12]],.d [0,9,11],.p 26 [.d [21,9],.d [31,14],.d [8,28],.d [1,5],.d [12,28],.d [30,16]],.d [11,26,28]],.d [8,30,2,11],.d [33,15,30,21],.p 16 [.d [8,30,28],.d [6,8,30],.d [11,2,8],.d [11,8,28]],.d [8,10,30,11]],.p 20 [.p 8 [.d [25,33,18],.d [4,13,26],.p 13 [.p 30 [.z,.z,.z,.z],.d [25,18],.d [25,26],.d [3,25],.d [25,23]],.d [33,13,26]],.p 30 [.d [25,33,26],.d [0,13,33],.d [13,33,7],.d [5,12,13],.d [16,13,33]],.p 15 [.d [2,7,30],.p 28 [.d [30,1],.d [33,30],.d [3,7],.d [30,24],.d [18,32]],.d [10,11,30],.d [5,13,24],.d [25,10,26]],.p 16 [.d [33,11,30],.d [11,33,30],.p 33 [.d [2,12],.d [6,12],.d [8,2],.d [2,12]],.p 33 [.d [28,13],.d [2,23],.d [8,6],.d [6,29]]],.p 33 [.d [6,28,30],.d [2,23,30],.d [8,10,12],.p 10 [.d [2,30],.d [23,30],.d [15,28],.d [6,30],.d [0,26]]]],.p 8 [.p 21 [.d [25,33,24],.d [16,25,33],.d [25,26,33],.d [25,26,33],.d [11,26,33]],.d [20,13,21,24],.d [4,20,21,30],.d [20,21,30,24],.d [20,18,21,22]],.p 8 [.p 21 [.d [25,28,31],.d [16,25,28],.d [25,26,28],.d [25,26,28],.d [11,26,28]],.d [20,13,21,28],.d [4,20,21,28],.d [20,21,28,30],.d [20,18,21,22]],.p 8 [.p 13 [.d [30,21,33],.p 8 [.d [4,25],.d [25,18],.d [25,33]],.d [25,18,26],.d [25,26,33],.d [25,23,26]],.p 20 [.d [7,30,33],.d [15,21,30],.d [16,33,17],.d [33,10,21]],.d [4,13,20,21],.p 13 [.d [20,25,26],.d [20,30,21],.d [20,30,21],.d [20,30,21]],.d [13,20,21,22]]],.p 6 [.p 33 [.d [3,23,26,29],.d [11,28,26,29],.d [11,20,28,26],.d [8,11,23,12],.d [11,20,23,26]],.p 1 [.d [23,28,20,21],.p 11 [.d [28,33,21],.d [1,6,14],.d [16,14,29],.d [21,14,20],.d [1,21,14],.p 14 [.d [4,19],.d [9,20],.d [24,32],.d [19,5],.d [4,19],.d [28,19]]],.p 6 [.p 26 [.d [2,9],.d [31,8],.d [1,31],.d [31,2],.d [16,31]],.d [26,10,24],.d [16,31,19]],.d [11,26,19,20],.d [11,31,5,19],.p 26 [.d [9,15,29],.d [31,8,15],.d [31,22,15],.d [16,31,15]]],.p 1 [.d [23,28,20,21],.p 31 [.d [26,9,20],.d [23,18,21],.d [0,14,20],.d [6,21,10],.d [21,14,20]],.p 26 [.d [31,9,20],.p 8 [.d [18,21],.d [3,18],.d [4,21],.d [21,33],.d [21,13]],.d [1,21,5],.d [21,12,24],.d [16,22,24]],.p 5 [.d [22,32,20],.d [18,0,20],.d [23,0,20],.d [28,10,30],.d [14,20,21],.d [30,15,21]],.d [11,26,15,29]],.p 11 [.d [33,3,26,27],.p 16 [.p 12 [.d [4,20],.d [2,34],.d [7,20],.d [17,20],.d [33,8],.d [20,22]],.d [6,2,26],.p 2 [.d [19,20],.d [20,32],.d [20,27],.d [7,27],.d [33,23]]],.p 21 [.d [31,2,9],.d [3,8,2],.d [31,0,2],.d [26,2,17],.d [11,7,26]],.d [1,21,2,30],.p 2 [.d [19,20,26],.d [29,32,25],.d [32,7,15],.d [7,27,26],.d [33,23,25],.d [16,12,27]]],.p 11 [.d [33,3,31,30],.d [16,31,10,34],.p 21 [.d [7,9,10],.d [3,31,8],.d [26,0,7],.d [31,10,30],.d [11,31,7]],.d [1,21,10,30],.p 31 [.d [21,9,10],.d [1,10,14],.d [26,23,20],.d [21,26,0],.d [26,27,20]]],.p 16 [.p 26 [.d [21,9,29],.d [31,1,14],.p 8 [.d [20,13],.d [21,3],.d [4,13],.d [33,13],.d [13,29]],.d [1,5,29],.p 12 [.d [4,30],.d [20,2],.d [7,22],.d [17,29],.d [8,33],.d [16,2]],.p 16 [.d [2,34]]],.p 11 [.d [33,3,26],.d [2,21,30],.d [1,2,21],.d [2,25,26]],.p 11 [.p 33 [.d [20,21],.d [2,3],.d [3,12],.d [3,19]],.d [21,29,32],.d [1,21,15],.p 25 [.d [3,20],.d [20,30],.d [30,13],.p 7 [.z,.z,.z,.z,.z],.d [0,9],.d [15,34]]]]],.p 11 [.p 3 [.p 33 [.d [6,15,23],.d [20,28,26],.d [15,23,26],.d [8,15,12],.d [15,29,26]],.d [21,8,28,34],.p 20 [.d [8,25,24],.d [30,33,7],.p 15 [.d [2,7],.d [30,24],.d [11,10],.d [5,28],.d [25,34]],.d [16,33,24],.d [33,10,30]],.p 20 [.p 8 [.d [13,33],.d [4,25],.d [25,26],.d [33,18]],.d [30,33,34],.d [7,30,10],.d [16,33,7],.d [33,7,10]],.d [13,20,28,17]],.p 6 [.d [33,28,26,34],.d [19,20,26,34],.d [1,2,30,34],.d [1,10,24,30],.p 16 [.d [1,2,30],.p 1 [.d [28,23],.d [26,14],.d [22,24],.d [26,5],.d [11,15]]]],.p 7 [.p 24 [.d [2,19,26],.p 29 [.d [4,19],.d [4,8],.d [19,26],.d [33,14]],.d [3,29,32],.d [29,32,26],.d [29,14,28]],.p 34 [.d [4,2,15],.d [4,2,15],.d [3,24,26],.d [9,2,13],.d [2,25,26]],.p 2 [.d [24,29,26],.d [34,10,26],.d [32,33,34],.d [6,32,34],.d [16,32,34]],.p 12 [.d [4,20,32],.d [34,20,32],.d [33,34,8],.d [16,2,34],.d [34,20,22]],.p 3 [.d [15,32,26],.d [20,21,28],.d [20,24,26],.d [20,34,28]],.d [21,17,20,32]],.p 1 [.d [28,20,26,34],.p 14 [.d [4,15,22],.d [9,15,27],.d [19,32,20],.d [5,20,31],.d [4,18,15],.d [24,28,30]],.d [6,26,15,19],.d [26,32,20,34],.p 5 [.d [32,22,20],.d [18,0,15],.d [0,23,15],.d [28,10,30],.p 14 [.d [4,22],.d [9,15],.d [32,19],.d [4,18],.d [28,24]],.p 30 [.d [8,24],.d [0,20],.d [22,20],.d [16,26]]]],.p 21 [.p 9 [.d [4,17,20],.d [4,20,22],.d [14,34,20],.d [34,0,20],.p 25 [.d [3,15],.d [8,31],.d [20,0],.d [20,30],.d [34,15]],.d [34,19,20]],.p 3 [.p 8 [.d [20,25],.d [15,30],.d [4,26],.d [26,33],.d [26,13]],.p 8 [.d [24,26],.d [20,25],.d [4,20],.d [20,25],.d [20,25]],.d [7,8,28],.p 8 [.d [26,34],.d [13,20],.d [4,20],.d [20,25],.d [20,25]]],.d [26,0,20,34],.p 7 [.d [24,26,17],.d [15,26,32],.d [2,26,34],.p 12 [.d [4,20],.d [17,20],.d [8,33],.d [16,2],.d [34,20]],.d [3,26,28]]]],.p 21 [.p 2 [.d [29,9,30,31],.d [9,10,12,32],.d [32,9,12,15],.d [7,9,30,31],.d [12,20,9,31],.p 6 [.d [33,23,30],.d [12,19,20],.d [11,12,20],.d [10,12,27],.d [16,31,12]]],.p 3 [.p 8 [.p 20 [.d [26,7],.d [2,12],.d [16,2],.d [2,12]],.d [25,2,18],.d [4,26,13],.d [26,13,33],.d [26,13,2]],.d [11,8,2,28],.p 8 [.d [25,26,2],.d [20,30,34],.d [4,20,26],.d [20,26,13],.d [20,26,13]],.p 8 [.d [25,26,28],.d [20,28,30],.d [4,20,26],.d [20,26,13],.d [20,26,13]],.p 8 [.d [25,26,2],.d [13,20,17],.d [4,20,26],.d [20,26,17],.d [20,26,18]]],.p 26 [.d [0,1,2,14],.d [8,31,0,2],.p 31 [.d [6,0,12],.d [1,13,2],.d [1,0,2],.d [1,0,2]],.p 31 [.d [1,0,2],.d [13,18,2],.p 6 [.d [23,20],.d [1,0],.d [0,20],.d [16,2]],.p 0 [.d [2,30],.d [13,22],.d [18,5],.d [5,17],.d [30,9],.d [10,30]]],.d [16,31,12,0]],.p 26 [.p 31 [.d [6,7,14],.d [1,13,2],.d [6,7,10],.d [1,2,14]],.p 8 [.p 13 [.d [30,2],.d [31,25],.d [9,18],.d [3,18],.d [17,18]],.d [4,13,20],.p 13 [.d [0,20],.d [31,30],.d [30,9],.d [3,30],.d [30,20]],.p 12 [.d [4,29],.d [13,22],.d [20,2],.d [7,20],.d [26,7]]],.d [1,2,5,17],.p 2 [.p 29 [.d [34,19],.d [4,12],.d [4,8],.d [7,24],.d [7,24]],.d [7,10,22],.d [32,15,17],.p 12 [.d [4,30],.d [7,22],.z,.d [8,17]],.d [7,20,22],.d [7,6,27]],.p 16 [.p 6 [.d [12,23],.d [31,1],.d [1,12],.d [12,27],.d [31,2]]]],.p 11 [.p 3 [.p 26 [.d [31,33],.d [8,13],.d [1,33],.d [33,22],.d [16,12]],.d [20,26,34],.d [7,26,33],.d [13,17,20]],.d [6,26,24,25],.p 7 [.d [24,26,20],.p 26 [.d [31,12],.d [8,13],.d [1,5],.d [15,22],.d [16,12]],.d [26,32,25],.d [2,17,20],.d [3,2,12]],.p 1 [.d [26,28,2],.d [31,2,14],.d [31,26,2],.d [26,32,20],.d [2,5,25]]]],.p 6 [.p 21 [.d [33,9,30,31],.p 3 [.d [20,26,23],.d [11,8,23],.d [33,26,28],.d [33,26,7],.d [28,33,26]],.p 26 [.d [33,0,1],.d [8,31,0],.d [31,33,0],.d [31,12,0],.p 16 []],.p 26 [.d [31,33,7],.d [8,13,7],.d [1,33,5],.p 12 [.d [4,33],.d [20,2],.d [33,22],.d [7,33],.d [8,7]],.p 16 []],.d [11,26,23,25]],.p 21 [.p 1 [.d [23,28,30],.d [26,31,9],.d [6,11,9],.d [9,30,32],.d [26,5,9],.d [11,9,15]],.d [3,8,31,19],.p 26 [.d [31,0,14],.d [8,1,13],.p 0 [.d [5,17],.d [13,5],.d [18,19],.d [30,23],.d [5,9],.p 5 [.z,.z,.z,.z]],.d [1,12,0],.p 16 []],.d [31,7,19,30],.d [11,31,19,25]],.p 11 [.d [33,1,3,30],.d [1,21,24,30],.p 21 [.d [31,9,15],.p 3 [.d [20,26],.d [8,15],.d [28,7],.d [8,15]],.d [31,0,15],.p 7 [.d [26,29],.d [2,26],.d [2,20],.d [12,15],.d [3,28]],.p 11 []],.p 1 [.d [28,23,25],.d [31,14,25],.d [26,32,25],.p 5 [.d [32,22],.d [18,0],.d [23,0],.d [28,10],.d [14,25],.d [15,30]]]],.p 2 [.p 19 [.d [21,24,30],.d [14,21,27],.d [24,21,27],.d [24,9,23],.d [24,33,21]],.d [21,10,30,32],.d [21,27,15,30],.d [20,7,27,26],.d [33,21,23,30]],.p 21 [.p 9 [.d [4,10,17],.d [4,10,22],.p 14 [.d [31,1],.d [24,27],.d [19,27],.d [4,19],.d [19,27]],.p 0 [.d [27,25],.d [10,13],.d [25,5],.d [30,23],.d [21,31],.d [19,30]],.d [34,10,13],.d [19,23,30]],.d [31,3,8,10],.p 26 [.d [31,1,0],.d [8,13,10],.p 1 [.d [18,10],.d [0,32],.d [11,0]],.p 12 [.d [4,0],.d [2,20],.d [7,0],.d [17,10],.d [8,33]],.p 16 []],.d [31,7,10,30],.d [11,31,10,25]]],.p 20 [.p 3 [.p 11 [.d [6,21,15],.d [21,33,32],.d [1,21,33],.p 15 [.d [2,28],.d [33,5],.d [20,28],.d [33,5],.d [25,33]]],.p 8 [.p 20 [.d [30,2],.d [30,33],.d [30,10]],.d [26,25,18],.d [4,13,15],.d [33,12,13],.d [13,15,22]],.p 21 [.p 26 [.d [34,1],.d [8,13],.d [1,34],.d [12,31]],.d [31,34,0],.p 34 [.d [29,15],.d [4,7],.d [4,7],.d [9,7],.d [7,24]],.p 11 [.d [6,34],.p 7 [.z,.z,.z,.z,.z],.d [1,24]]],.p 21 [.d [26,28,7],.d [28,31,0],.p 28 [.d [1,17],.d [6,33],.d [5,17],.d [15,14],.d [15,18]],.p 11 [.d [6,7],.p 28 [.z,.z,.z,.z,.z],.d [7,1]]],.p 21 [.d [26,9,15],.d [13,15,17],.p 7 [.d [34,24],.d [2,13],.d [20,2],.d [12,13],.d [11,13]],.d [11,13,17]]],.p 30 [.p 8 [.p 3 [.d [11,33],.d [34,0],.d [28,0],.d [13,0]],.p 21 [.p 0 [.z,.z,.z,.z,.z,.z],.d [26,18],.d [26,0],.d [25,26]],.d [4,13,21],.d [13,21,12],.d [13,21,22]],.p 25 [.d [0,8,7],.d [8,5,9],.d [0,11,8],.d [0,8,15]],.p 25 [.p 8 [.d [3,22],.d [13,21],.d [4,21],.d [12,21],.d [18,21]],.d [0,12,9],.d [11,12,17],.d [12,21,15]],.d [25,5,8,14]],.p 2 [.p 12 [.d [4,21,19],.d [25,29,17],.d [30,29,17],.d [8,7,33],.d [26,29,22]],.d [12,21,10,27],.d [12,15,21,32],.p 7 [.d [29,21,24],.d [25,33,17],.d [3,12,23],.d [11,12,32],.p 12 [.d [29,34],.d [30,33],.d [8,17],.d [17,26]]],.p 6 [.d [33,7,23],.d [7,19,1],.d [11,12,24],.d [7,10,27]]],.p 15 [.p 2 [.d [7,33,10],.d [7,33,27],.p 7 [.d [29,21],.d [12,25],.d [3,10],.d [11,10],.d [32,10]],.d [6,7,27]],.p 21 [.d [26,33,9],.d [3,8,5],.d [31,33,0],.d [7,33,5],.d [11,25,5]],.p 11 [.d [3,10,1],.d [6,21,24],.d [7,33,1],.d [25,33,1]],.d [5,21,33,24],.d [25,10,33,34]],.p 10 [.p 2 [.p 21 [.d [26,9],.d [3,8],.d [31,0],.d [7,19],.d [11,25]],.d [15,29,21],.d [29,21,32],.d [6,29,21]],.d [21,29,5,23],.d [15,21,29,28],.p 6 [.p 33 [.d [3,11],.d [2,28],.d [8,12],.d [23,21]],.d [21,29,1],.d [11,29,31],.d [2,21,27]],.p 0 [.d [21,27,29],.d [30,25,29],.d [30,21,29],.p 29 [.d [2,31],.d [7,19],.d [4,12],.d [4,8],.d [33,31]],.d [25,29,9]]]]],.p 12 [.p 2 [.p 7 [.p 29 [.p 16 [.d [3,6],.d [34,21],.d [2,12],.d [20,11],.d [6,26]],.d [4,8,19],.p 20 [.d [3,10],.d [8,25],.d [15,30],.d [16,6]],.p 30 [.d [20,8],.d [25,13],.d [0,18],.p 12 [.z,.z,.z,.z],.d [5,14],.d [16,26]]],.p 2 [.d [24,10,27],.d [24,23,30],.d [24,27,30],.d [12,16,24]],.p 12 [.d [24,22,25],.d [17,24,30],.d [2,16,17],.d [17,24,26]],.p 24 [.d [34,1,30],.d [32,34,14],.d [19,28,30],.d [34,3,19],.d [34,3,14]],.p 24 [.d [32,34,6],.p 11 [.d [3,28],.d [29,6],.d [16,21],.d [34,1],.d [21,34]],.d [32,3,19],.d [32,34,19],.d [32,34,14]],.p 17 [.d [21,24,22],.d [4,21,24],.d [12,34,19],.d [34,30,19],.d [34,27,30]]],.p 29 [.d [24,10,27,30],.d [7,16,10,27],.d [4,7,8,10],.d [20,7,34,27],.d [7,10,34,27]],.p 29 [.p 7 [.d [12,24,25],.p 24 [.d [32,3],.d [19,3],.d [32,34],.d [32,3],.d [32,3]],.p 24 [.d [1,30],.d [32,11],.d [34,3],.d [11,5],.d [11,14]],.d [32,17,21]],.p 16 [.d [32,34,6],.d [21,32,6],.d [2,12,34],.d [20,34,11],.d [34,6,26]],.d [4,32,8,15],.p 20 [.d [10,32,34],.d [8,10,25],.d [30,32,34],.d [10,16,32]],.d [19,34,30,33]],.p 7 [.p 24 [.d [1,30,33],.d [32,19,30],.d [34,3,23],.d [15,23,30],.p 14 [.d [1,30],.d [4,22],.d [19,27],.d [5,33],.d [4,30]]],.d [12,29,34,23],.d [29,34,23,30],.d [29,32,34,23],.d [29,17,21,23]],.p 7 [.p 24 [.d [27,1,30],.d [32,6,14],.d [34,6,27],.d [6,15,27],.p 6 [.d [14,23],.d [19,1],.d [29,11],.d [10,14],.d [16,20]]],.d [12,29,27,34],.d [29,27,34,28],.d [29,32,34,30],.p 29 [.p 11 [.d [3,27],.d [6,24],.p 17 [.z,.z,.z,.z,.z],.d [16,21],.d [16,34]],.d [4,6,21],.d [20,17,21],.d [6,17,21]]],.p 12 [.p 16 [.d [29,3,30],.d [6,17,25],.d [29,11,17],.d [6,20,34],.d [29,26,17]],.p 7 [.d [16,17,24],.d [29,17,28],.d [29,32,17],.d [29,21,22]],.p 7 [.p 16 [.d [24,30],.d [29,6],.d [33,34],.d [6,20],.d [33,8]],.d [29,30,34],.d [29,32,30],.d [17,29,21]],.p 7 [.d [16,22,24],.d [29,22,26],.d [29,32,26],.d [17,29,21]]]],.p 7 [.p 20 [.p 3 [.d [11,17,28],.d [16,33,17],.d [8,21,15],.p 34 [.d [4,15],.d [16,21],.d [9,13],.d [25,17]],.d [7,24,30],.p 13 [.d [25,24],.d [8,24],.d [18,24],.d [34,24],.d [23,24]]],.p 8 [.p 3 [.d [16,17],.d [8,16],.d [34,33],.d [7,16],.d [13,16]],.p 3 [.d [21,33],.p 34 [.z,.z,.z,.z],.d [7,24],.d [21,24]],.d [13,26,24],.p 4 [.d [29,34],.d [29,9],.d [29,14]],.d [12,33,24],.d [18,17,24]],.d [25,10,17,24],.d [25,16,17,24],.d [25,29,10,17]],.p 2 [.p 20 [.p 24 [.d [34,1],.d [34,14],.d [19,32],.d [15,3],.d [34,3]],.d [15,8,17],.d [25,24,10],.d [15,16,17],.d [29,15,30]],.d [29,34,27,30],.d [29,32,34,23],.d [29,27,34,30],.d [12,29,32,34]],.p 20 [.p 15 [.d [29,34,5],.d [20,28,34],.d [28,29,34],.d [5,24,17],.d [25,28,29]],.p 3 [.p 29 [.d [2,24],.d [16,17],.d [4,11],.d [20,8],.d [8,11]],.d [16,28,17],.d [21,28,29],.d [8,24,17],.d [8,34,28]],.d [15,3,29,30],.p 25 [.d [3,29,0],.d [30,3,29],.d [30,3,29],.d [15,30,3]],.p 25 [.p 3 [.d [10,33],.d [16,33],.d [8,10],.d [10,13],.d [34,10]],.d [30,3,10],.d [30,3,10],.d [15,30,3]]],.p 20 [.d [3,15,29,32],.p 29 [.d [2,24,8],.d [16,32,17],.d [4,11,32],.d [20,8,11],.d [8,11,19]],.d [15,29,30,32],.d [25,16,32,17],.p 25 [.p 10 [.d [2,34],.d [32,34],.d [15,32],.d [32,0],.d [32,34]],.d [30,10,34],.d [30,10,21],.d [15,30,32]]],.p 20 [.d [3,15,29,30],.p 21 [.d [26,29,34],.p 3 [.d [11,28],.d [8,16],.d [24,13],.d [17,29]],.p 8 [.d [3,29],.d [16,13],.d [4,16],.d [12,29],.d [16,18]],.d [34,8,31],.d [25,11,8]],.d [15,21,29,30],.p 25 [.d [16,0,13],.d [30,21,29],.p 30 [.d [0,11],.d [12,17],.d [5,11],.d [11,26]],.d [15,21,30]],.p 25 [.p 10 [.d [2,32],.d [21,5],.d [15,0],.d [0,6],.d [21,19]],.d [30,10,21],.d [30,10,11],.d [15,21,30]]]],.p 17 [.p 20 [.d [25,3,27,29],.p 25 [.d [8,27,34],.d [30,8,9],.d [30,21,27],.d [30,15,8]],.d [15,0,27,29],.p 16 [.d [3,0,6],.d [0,11,27],.d [6,21,29],.d [12,2,34],.d [30,6,26]],.p 10 [.d [2,0,34],.p 27 [.d [22,23],.d [5,9],.d [2,5],.d [5,13],.d [17,5]],.d [15,0,27],.d [0,6,34],.p 27 [.d [5,22],.p 9 [.z,.z,.z,.z,.z,.z],.d [2,6],.d [19,13],.d [17,19]]]],.p 4 [.p 20 [.d [25,3,14],.d [25,8,14],.d [15,14,29],.p 16 [.d [3,6],.d [11,14],.d [34,6],.d [12,2],.d [30,6]],.p 10 [.d [2,14],.d [0,14],.d [15,14],.d [6,14],.d [0,14]]],.p 22 [.d [9,20,5],.d [9,20,32],.d [9,20,18],.d [12,9,20]],.p 22 [.d [9,20,5],.d [9,20,32],.d [8,9,29],.d [12,9,18]]],.p 20 [.p 22 [.d [25,27,5],.d [4,9,15],.d [25,32,1],.d [25,18,29],.d [12,25,26]],.d [25,3,22,29],.d [3,15,22,29],.p 3 [.d [16,22,13],.d [33,22,34],.p 8 [.d [13,16],.d [4,16],.d [12,33],.d [16,18]],.d [16,13,22],.d [7,16,13]],.p 3 [.d [10,22,33],.d [16,33,10],.d [8,10,21],.d [10,13,22],.d [7,10,13]]],.p 7 [.d [20,21,22,24],.d [34,2,20,22],.d [34,20,22,28],.p 34 [.p 16 [.d [3,22],.d [11,20],.d [12,2],.d [29,6],.d [20,22]],.d [3,22,24],.d [21,20,22],.d [21,15,22]]],.p 20 [.d [3,22,25,29],.d [25,22,29,31],.d [15,22,29,31],.p 16 [.d [3,22,6],.d [22,34,31],.d [21,6,22],.d [12,34,2],.d [30,34,6]],.p 10 [.d [2,22,34],.d [27,0,34],.d [15,27,28],.p 27 [.d [5,6],.d [22,6],.d [2,22],.d [6,22]],.d [0,27,34]]]],.p 20 [.p 25 [.p 20 [.p 3 [.d [33,10],.d [33,8],.d [8,21],.d [10,24],.d [7,28],.d [17,13]],.p 15 [.d [7,2],.d [10,16],.d [16,1],.d [5,16],.d [25,16]],.d [10,33,34]],.p 8 [.d [16,0,13],.p 21 [.d [26,33],.d [16,33],.d [31,33],.d [7,17],.d [25,11]],.d [3,26,0],.d [4,3,0],.d [3,18,22]],.d [30,8,9,15],.p 30 [.d [0,8,11],.d [5,8,11],.p 8 [.d [21,15],.d [16,13],.d [3,16],.d [4,3],.d [3,16]]],.p 30 [.p 0 [.d [17,8],.d [8,10],.d [21,5],.d [5,8]],.d [5,8,14],.p 8 [.d [26,29],.d [16,13],.d [3,16],.d [4,3],.d [3,16]]]],.p 25 [.p 30 [.d [5,13,29],.d [0,13,14],.d [0,16,26]],.p 0 [.d [17,22,29],.d [30,9,18],.d [5,9,29],.p 21 [.d [26,29],.d [8,9],.d [9,16],.d [17,7],.d [25,9]],.p 10 [.d [2,9],.d [5,9],.d [20,15],.d [31,33],.d [20,33]]],.p 21 [.d [9,26,11],.p 8 [.d [13,16],.d [3,26],.d [4,3],.d [3,18]],.p 16 [.d [8,3],.p 11 [.z,.z,.z,.z],.d [12,2],.d [20,6],.d [30,26]],.d [0,11,31],.d [7,17,33]],.p 15 [.p 7 [.d [34,2],.d [2,3],.d [2,11],.d [17,21]],.d [5,28,29],.p 20 [.d [10,16],.z],.p 11 [.d [3,1],.d [33,24],.d [33,1],.d [16,21],.d [7,33]],.d [5,33,24]]],.p 30 [.p 25 [.d [8,15,9],.d [0,8,15],.p 0 [.d [17,8],.d [30,8],.d [5,8],.d [21,10],.d [8,19]]],.p 0 [.d [17,8,15],.d [8,15,23],.d [5,8,31],.d [25,5,8],.d [5,8,19]],.d [5,8,14,34],.p 8 [.d [33,15,26],.d [3,16,15],.d [13,16,15],.d [4,16,26],.d [16,18,26]]],.p 30 [.p 25 [.d [8,6,9],.d [0,8,6],.d [15,0,8]],.d [0,8,6,34],.d [5,8,6,14],.p 8 [.d [16,3,26],.d [3,21,6],.p 13 [.d [33,31],.d [18,33],.d [3,17],.d [18,33]],.d [4,26,33],.d [18,26,33]]],.p 30 [.p 25 [.d [8,10,9],.d [0,8,11],.d [15,0,8]],.p 0 [.d [17,8,10],.d [8,23,34],.d [10,8,34],.d [25,10,8],.d [5,8,19]],.d [5,8,14,34],.p 16 [.d [3,10,26],.d [8,33,10],.d [8,33,10],.d [12,8,33]]]],.p 2 [.p 16 [.p 8 [.d [25,33,24],.d [20,30,21],.d [20,30,19],.d [4,20,30],.d [20,30,22]],.p 29 [.d [7,20,19],.d [4,8,24],.d [24,30,10],.p 20 [.d [33,24],.d [8,25],.d [30,10],.d [16,33]]],.p 11 [.d [33,3,30],.d [6,21,30],.d [7,20,19],.d [1,20,21],.p 20 [.d [3,15],.d [8,24],.d [25,33],.d [16,25],.d [25,29]]],.p 6 [.d [33,30,34],.d [30,34,1],.d [11,19,30],.d [2,19,30],.d [19,30,31]],.d [20,26,34,19]],.p 16 [.d [8,33,27,34],.p 20 [.d [3,25,6],.d [8,25,6],.d [30,33,15],.d [16,10,27],.d [29,30,6]],.d [29,11,30,27],.d [29,6,30,32],.d [20,26,34,27]],.p 7 [.p 16 [.d [8,24,33],.d [29,24,30],.d [34,11,20],.d [6,30,32],.d [20,24,26]],.d [29,30,32,34],.p 29 [.p 20 [.d [3,25],.d [25,8],.d [30,10],.d [16,15],.d [29,10]],.d [4,16,15],.p 16 [.d [8,10],.d [10,21],.d [20,11],.d [11,34]],.d [16,19,15]],.d [17,29,32,21]],.p 16 [.p 8 [.d [25,29,23],.d [20,30,21],.d [20,30,23],.d [4,20,30],.d [20,30,22]],.p 33 [.p 20 [.d [3,15],.d [8,25],.d [33,15],.d [16,6],.d [29,10]],.d [3,6,23],.d [6,15,23],.d [29,6,23]],.d [29,11,30,23],.p 29 [.d [7,33,24],.d [4,8,33],.d [20,34,6],.d [34,6,30]],.d [20,26,34,23]],.p 16 [.d [33,8,27,34],.p 20 [.d [3,15,27],.d [8,25,27],.d [33,15,30],.d [16,6,27],.d [29,10,30]],.d [29,6,21,27],.p 29 [.d [7,24,27],.d [4,8,27],.d [20,34,27],.d [33,34,19]],.d [6,20,26,27]]],.p 20 [.d [22,25,26,3,29],.p 25 [.p 30 [.d [8,5,34],.d [0,8,14],.d [16,0,13]],.p 0 [.p 17 [.d [4,26],.d [3,9],.d [7,8],.d [8,9]],.d [30,22,29],.d [22,26,10],.d [22,21,29],.d [22,10,26]],.p 8 [.d [16,3,22],.d [3,22,26],.d [13,21,22],.p 4 [.d [17,26],.d [9,11],.d [21,22]],.d [21,18,29]],.p 8 [.d [16,3,15],.d [3,21,15],.d [13,15,22],.d [4,26,15],.d [26,15,18]]],.p 30 [.d [25,22,26,33],.d [0,15,26,33],.d [5,33,14,34],.p 16 [.p 8 [.d [13,15],.d [26,3],.d [4,3],.d [3,18]],.d [33,15,22],.d [33,15,21],.d [20,33,15]]],.p 16 [.d [8,30,33,34],.p 30 [.d [25,22,26],.d [0,26,11],.d [5,11,14],.p 16 [.d [21,22]]],.d [30,6,21,22],.p 6 [.d [33,22,34],.d [22,29,31],.d [11,22,29],.d [2,22,34],.d [10,22,31]]],.p 30 [.d [25,10,22,26],.p 0 [.d [17,10,26],.d [22,26,23],.d [10,22,21],.d [25,10,22],.d [22,26,19]],.p 5 [.d [10,26,34],.d [0,26,23],.d [15,22,26],.d [10,22,34],.d [10,15,22]],.p 16 [.d [8,33,10],.d [29,6,22],.d [10,11,22]]]]],.p 34 [.p 29 [.p 2 [.d [7,9,10,30],.d [32,9,15,17],.p 12 [.d [7,9,30],.p 9 [.d [21,26],.d [4,19],.d [14,22],.d [19,22],.d [34,19],.d [22,23]],.d [17,30,9],.d [2,17,16],.d [17,26,19]],.p 7 [.d [12,20,9],.d [17,20,9],.d [32,17,20],.d [20,21,19]],.p 7 [.d [12,20,27],.d [17,20,9],.d [32,17,20],.d [20,21,27]],.p 7 [.p 16 [.d [20,9],.d [29,6],.d [34,11],.d [6,9],.d [20,26]],.d [12,16,9],.d [12,32,16],.d [12,16,9]]],.p 16 [.d [24,7,8,9],.d [34,21,6,30],.d [2,11,9,17],.p 11 [.d [3,33,9],.d [6,7,9],.d [24,9,17],.d [24,1,7],.d [21,24,25]],.d [6,20,26,17]],.p 4 [.p 24 [.d [6,11,8],.d [19,7,8],.d [34,14,3],.d [14,7,8],.p 7 [.d [2,15],.d [2,8],.d [12,20],.d [3,22],.d [11,32],.d [20,21]]],.d [9,24,7,8]],.d [24,7,9,10,30],.p 19 [.d [6,7,9,30],.p 20 [.d [24,7,27],.d [8,24,25],.d [2,24,30],.d [7,10,24],.d [6,16,7]],.d [9,20,17,32],.d [24,9,10,7],.d [24,20,17,23]]],.p 16 [.p 21 [.p 26 [.d [1,3,14],.d [31,3,30],.d [1,8,5],.d [8,31,11],.d [16,8,31]],.d [9,11,17,20],.d [3,8,9,31],.p 3 [.d [7,8,9],.d [7,8,9],.d [34,7,8],.d [8,9,11],.d [7,8,9]],.p 3 [.d [8,9,17],.d [11,8,9],.d [34,8,17],.d [7,8,9],.p 8 [.d [9,33],.d [20,25],.d [4,13],.d [13,20],.d [13,20]]]],.p 29 [.d [21,24,2,30],.d [4,8,6,17],.p 21 [.d [26,6,17],.d [8,3,9],.d [9,31,30],.d [7,9,6],.d [11,9,17]],.p 19 [.d [20,21,1],.d [6,21,14],.d [24,9,20],.d [6,9,17],.d [6,21,30]]],.p 11 [.p 3 [.d [12,21,15],.d [8,2,9],.d [34,21,12],.p 21 [.d [7,26],.d [7,9],.d [9,12],.d [11,9]],.d [21,12,13]],.d [6,12,21,24],.p 7 [.d [12,21,15],.d [21,32,30],.d [2,20,21],.d [12,2,3],.d [12,2,20]],.d [1,12,21,15],.p 12 [.d [7,9,30],.d [7,20,9],.d [2,20,9],.d [17,33,8],.d [17,2,20]]],.p 6 [.p 11 [.d [3,9,30],.d [6,33,21],.d [33,7,9],.d [33,1,21],.d [33,28,9]],.p 11 [.d [33,3,1],.d [6,21,24],.d [1,7,9],.d [21,15,19],.d [1,9,17]],.d [1,21,24,30],.d [11,2,9,17],.d [11,31,10,30]],.p 11 [.p 3 [.p 21 [.d [33,17],.d [3,26],.d [26,9],.d [26,7],.d [11,26]],.d [20,26,17],.d [34,20,21],.p 20 [.d [8,21],.d [12,21],.d [7,26],.d [29,7]],.d [20,21,13]],.d [6,20,21,24],.p 7 [.d [2,21,15],.d [2,12,21],.d [12,20,21],.d [3,26,28],.d [20,26,32]],.p 1 [.d [20,21,28],.d [20,21,14],.d [6,26,20],.d [26,20,32],.d [20,21,5]],.p 20 [.d [3,15,26],.d [30,8,9],.p 7 [.d [12,15],.d [2,26],.d [3,12],.d [12,21]],.d [15,33,26],.d [29,25,10]]]],.p 24 [.d [29,2,3,9,30],.p 11 [.d [1,9,17,20],.d [29,16,1,9],.d [3,6,9,30],.d [3,6,9,30],.p 21 [.d [1,3,30],.d [1,9,8],.d [3,1,9],.d [3,1,9]]],.p 19 [.d [1,6,3,9],.p 3 [.p 15 [.d [2,17],.d [32,17],.d [20,32],.d [1,11],.d [24,5],.d [34,32]],.d [11,20,17],.d [16,33,17],.d [21,8,27],.d [7,28,27],.d [13,20,32]],.d [9,3,10,30],.d [14,3,23,32],.d [29,9,3,30]],.p 3 [.p 5 [.d [32,9,17],.p 0 [.d [22,27],.d [30,9],.d [5,17],.d [21,18],.d [17,18],.d [19,25]],.p 0 [.d [22,27],.d [17,9],.d [21,30],.d [30,10],.d [19,25]],.d [15,30,9],.d [1,30,9],.p 14 [.d [1,26],.d [4,22],.d [19,27],.d [4,9],.p 24 []]],.d [11,20,5,9],.d [16,15,8,9],.p 21 [.d [8,15,17],.d [8,9,15],.d [7,8,9],.d [11,8,9]],.d [7,28,9,30],.p 13 [.p 15 [.d [7,0],.d [28,20],.d [33,5],.d [11,20],.d [34,20]],.d [8,15,26],.d [15,18,9],.d [34,20,5],.d [9,15,30]]],.p 14 [.d [1,3,9,30],.p 4 [.d [29,3,22],.d [14,3,18]],.d [19,3,27,30],.p 9 [.d [21,26,20],.p 5 [.d [22,3],.d [30,3],.d [3,10],.d [0,15],.d [26,0]],.d [34,5,3],.d [19,5,3]],.d [4,9,30,3]]],.p 13 [.p 0 [.p 20 [.d [3,15,22],.d [30,8,27],.d [25,2,22],.d [25,10,22],.d [16,25,22],.d [25,29,10]],.p 30 [.d [17,5,8],.d [12,5,18],.d [17,20,14],.d [16,17,5]],.d [5,17,20,23],.p 21 [.d [9,17,26],.p 13 [.d [26,3],.d [18,3],.d [31,8],.d [3,17]],.p 7 [.d [31,2],.d [2,31],.d [17,20],.d [3,31],.d [11,20]],.d [17,11,20]],.p 9 [.d [21,26,20],.d [4,17,20],.d [14,17,20],.d [17,19,23]],.p 10 [.p 17 [.d [7,27],.d [30,12],.d [13,25],.d [21,7],.d [25,31]],.d [5,17,19],.d [15,17,19],.d [17,20,19],.p 29 [.d [24,2],.d [16,11],.d [4,17],.d [17,33]]]],.p 21 [.p 9 [.d [4,3,26],.d [3,14,27],.d [0,3,26],.d [3,19,26]],.p 0 [.d [3,30,31],.d [3,31,5],.d [30,3,31],.d [9,30,3],.d [30,3,10]],.p 3 [.p 7 [.d [25,2],.d [20,2],.d [12,15],.d [3,25],.d [25,32]],.d [7,30,33],.d [16,7,33],.p 8 [.d [25,28],.d [13,20],.d [4,20],.d [20,30],.d [20,30]],.d [13,7,30]],.p 3 [.d [11,17,8],.p 25 [.d [17,28],.d [7,30],.d [9,0],.p 34 []],.d [11,25,33],.d [7,8,28],.d [13,11,25]]],.p 8 [.p 25 [.d [3,20,26],.d [7,26,18],.p 9 [.d [21,18],.d [4,26],.d [26,0],.d [26,0]],.d [21,11,18],.p 34 []],.p 3 [.d [16,25,18],.d [16,17,18],.d [16,7,28],.d [13,16,33]],.p 4 [.d [9,29,30],.p 29 [.d [24,30],.d [16,11],.d [30,10],.d [20,30]]],.p 30 [.d [0,12,33],.d [18,20,26],.d [12,5,18],.d [16,17,18]],.p 30 [.d [18,0,20],.p 12 [.d [7,26],.d [7,20],.d [16,2],.d [20,22]],.d [5,17,20],.p 16 [.d [29,11],.p 12 [.z,.z,.z],.d [6,17]]]],.p 18 [.p 30 [.d [8,25,1],.d [18,0,20],.d [12,1,28],.d [5,17,20],.d [16,26,17]],.p 0 [.d [23,20,22],.p 17 [.d [7,25],.d [30,12],.d [13,3],.d [21,7],.d [27,20]],.d [21,23,5],.d [9,5,17],.d [23,5,17]],.d [4,30,23,31],.p 8 [.d [23,25,22],.d [30,3,23],.d [4,30,29],.d [30,20,23]],.d [30,23,31,32]],.p 3 [.p 25 [.p 8 [.d [3,16],.d [4,20],.p 20 [.z,.z,.z,.z],.d [18,20]],.p 17 [.d [30,7],.d [7,22],.d [21,30],.d [30,7]],.d [9,30,15],.d [21,30,11],.p 34 []],.p 11 [.d [24,20,1],.d [16,29,28],.d [7,30,33],.d [1,15,30],.d [21,25,28]],.p 8 [.d [16,25,33],.d [4,16,33],.p 16 [.d [29,11],.d [20,30],.d [12,6],.d [20,26]],.d [16,18,33]],.p 7 [.d [15,30,2],.d [2,28,30],.d [12,20,28],.d [11,20,28],.d [17,21,20]]],.p 17 [.p 0 [.d [18,5,20],.p 30 [.d [8,5],.d [17,5],.d [20,22],.d [5,16]],.d [21,23,30],.p 9 [.d [21,23],.d [4,23],.d [23,27],.d [30,19]],.d [23,30,10]],.d [7,23,25,27],.p 12 [.d [7,22,23],.d [8,23,27],.d [16,2,22],.d [26,20,23]],.d [21,7,30,23],.p 30 [.d [8,25,23],.d [0,18,20],.d [5,20,31],.d [16,26,23]]]],.p 9 [.p 21 [.p 3 [.p 13 [.d [25,26],.d [30,31],.d [26,8],.d [3,26],.d [26,8]],.d [11,13,20],.d [16,13,15],.d [7,8,28],.d [8,15,31]],.p 26 [.d [31,0,14],.d [13,8,15],.d [1,0,20],.d [12,0,15],.d [16,0,15]],.p 7 [.d [26,2,25],.d [2,15,26],.d [12,15,31],.p 3 [.d [26,28],.d [15,25],.d [15,16],.d [17,13]],.d [11,20,26]],.d [11,17,26,20]],.p 4 [.d [29,8,14,15],.p 15 [.p 3 [.d [11,17],.d [16,8],.d [21,8],.d [7,28],.d [13,22]],.p 7 [.d [12,18],.d [12,20],.d [3,20],.d [20,2],.d [21,20]],.d [20,5,17],.d [10,25,18],.d [20,11,17],.d [20,24,5]]],.p 14 [.p 26 [.d [13,1,20],.d [31,5,20],.d [1,12,27],.d [16,1,17]],.d [24,17,20,32],.d [19,5,17,20],.d [4,19,30,15],.d [24,30,27,28]],.p 0 [.p 22 [.d [5,20,32],.p 17 [.d [25,27],.d [12,27],.d [21,7],.d [12,31]],.d [27,30,1],.d [27,30,15],.d [12,26,27]],.p 25 [.p 3 [.d [11,13],.d [16,13],.d [21,8],.d [13,7],.z],.d [30,13,15],.p 20 [.d [13,15],.d [7,12],.d [7,12],.d [7,12]],.d [21,20,11]],.d [17,5,18,20],.p 30 [.d [25,5,8],.d [22,20,23],.d [14,17,20],.d [5,16,17]],.d [21,30,31,15],.p 30 [.d [25,10,19],.d [22,10,19],.d [5,14,17],.d [16,17,26]]],.p 19 [.d [24,29,25,2],.p 25 [.d [3,31,30],.d [15,31,8],.d [20,0,13],.d [20,30,31],.d [21,20,30]],.d [24,25,23,32],.p 0 [.d [22,25,10],.p 13 [.d [21,3],.d [26,8],.d [31,18],.d [3,23],.d [17,10]],.d [25,5,18],.p 25 [.d [30,3],.d [5,17],.d [30,20],.d [21,30]],.d [21,30,31]],.p 29 [.d [16,11,17],.d [4,25,23],.p 10 [.d [2,25],.d [0,15],.d [5,23],.d [20,23],.d [6,15]]]]]],.p 9 [.p 21 [.p 26 [.p 1 [.p 3 [.d [8,15],.d [20,11],.d [16,28],.d [34,8],.d [8,7],.d [28,8]],.d [31,3,19],.d [6,3,22],.d [3,30,32],.d [26,3,5],.d [11,22,13]],.d [14,31,3,22],.d [1,8,13,14],.p 8 [.d [12,13,14],.d [12,13,14],.d [4,3,12],.d [3,14,31],.d [12,3,14]],.p 8 [.d [30,16,31],.d [13,14,20],.d [4,16,3],.d [12,3,14],.d [16,3,14]]],.p 34 [.d [16,7,14,22],.p 3 [.d [16,24,22],.d [16,24,22],.d [8,11,14],.d [16,7,24],.d [16,13,17]],.d [9,13,16,22],.d [16,14,15,22]],.p 26 [.p 31 [.p 0 [.d [17,6],.d [13,22],.d [22,6],.d [30,6],.d [9,30],.d [30,10]],.d [1,13,20],.d [1,0,20],.d [1,17,20]],.p 8 [.d [13,14,22],.d [16,3,14],.d [4,13,20],.d [12,13,14],.d [13,14,20]],.d [1,14,0,20],.p 12 [.d [14,0,2],.d [7,14,20],.d [17,14,20],.d [8,14,0],.d [16,2,14]],.p 16 [.d [8,3,14],.d [11,14,22],.d [12,14,0],.d [6,14,22]]],.p 17 [.d [0,26,7,27],.p 12 [.d [7,22,31],.d [17,20,26],.d [22,20,31],.d [16,22,2],.p 20 [.d [3,30],.d [8,31],.d [25,31],.d [16,25],.d [25,10]]],.p 12 [.p 26 [.d [1,2],.d [31,8],.d [31,14],.d [12,22],.d [16,30]],.d [7,8,31],.d [7,16,31],.d [22,7,20]],.d [22,3,13,14],.p 22 [.p 7 [.d [34,26],.d [26,2],.d [12,30],.d [3,26],.d [11,20]],.d [27,7,26],.d [27,7,8],.d [12,27,30]]],.p 11 [.p 3 [.p 26 [.d [1,30],.d [31,8],.d [31,14],.d [31,12],.d [16,31]],.d [16,8,31],.d [34,20,26],.d [7,26,33],.d [17,13,20]],.d [26,6,24,25],.d [16,29,31,22],.p 7 [.d [34,29,26],.d [26,2,15],.d [2,26,25],.d [12,20,31],.d [3,26,28]],.p 1 [.d [26,28,20],.p 15 [.d [3,22],.d [7,32],.d [28,20],.d [10,25],.d [20,5],.d [34,20]],.d [6,26,14],.d [31,26,14],.d [31,14,22]]]],.p 19 [.p 29 [.p 34 [.d [21,16,22],.d [24,2,3],.d [9,2,13],.d [2,22,25]],.p 16 [.d [24,2,8],.d [34,21,2],.d [11,12,27],.d [2,11,22],.d [26,2,11]],.d [4,24,2,8],.p 24 [.d [6,11,22],.d [14,19,2],.d [34,2,3],.p 2 [.d [32,30],.d [32,10],.d [7,20],.d [10,27],.d [6,15],.d [12,16]],.d [14,2,22]],.p 19 [.p 6 [.d [20,24],.d [11,20],.d [24,1],.d [24,1],.d [16,24]],.d [14,20,22],.d [24,10,22],.d [9,24,20]]],.p 31 [.p 14 [.d [19,26,24],.p 26 [.d [5,6],.d [1,20],.d [5,12],.d [30,16]],.d [4,26,6],.d [24,26,20]],.p 1 [.d [6,13,22],.d [18,23,24],.p 6 [.d [18,20],.d [23,29],.d [23,18],.d [31,23],.d [16,23]],.d [26,6,5],.d [6,18,15]],.d [21,1,0,20],.p 1 [.d [18,23,20],.d [6,24,10],.p 10 [.d [2,30],.d [23,0],.d [5,28],.d [15,27],.d [19,0],.d [29,27]],.d [26,5,20],.d [11,22,10]],.p 1 [.d [6,17,18],.d [17,24,11],.d [6,17,32],.d [26,6,17],.d [6,17,15]]],.p 14 [.d [26,31,24,20],.p 24 [.d [29,34,5],.p 1 [.d [6,5],.d [6,5],.d [26,6],.d [5,6]],.d [34,3,5],.p 15 [.d [3,22],.d [2,22],.d [5,20],.d [10,22],.d [1,20],.d [34,20]],.d [14,5,20]],.d [4,24,30,27],.p 30 [.d [8,25,27],.d [20,0,13],.d [0,18,20],.d [12,27,28],.d [26,16,27]]],.p 0 [.p 17 [.d [12,10,25],.p 12 [.d [22,2],.d [22,20],.d [2,22],.d [26,20]],.d [30,3,10],.d [21,7,30],.d [27,31,30]],.d [22,10,13,25],.p 22 [.p 32 [.d [27,18],.d [2,10],.d [22,1],.d [7,10],.p 10 [.z,.z,.z,.z,.z]],.d [30,17,10],.d [27,1,20],.d [27,5,8],.d [12,26,27]],.p 30 [.d [5,25,8],.d [17,5,20],.d [14,22,20],.d [5,16,23]],.p 21 [.d [30,31,3],.d [30,31,34],.p 17 [.d [30,31],.d [12,31],.d [30,13],.d [30,22]],.d [30,31,11]],.p 9 [.d [30,34,10],.d [19,30,10]]],.p 9 [.p 0 [.d [17,20,23],.d [22,13,20],.d [22,25,23],.p 30 [.d [5,8],.d [17,5],.d [14,22],.d [5,25]],.d [21,30,31]],.d [34,13,20,22]],.p 29 [.d [24,7,22,33],.p 6 [.d [16,23,22],.d [24,1,16],.d [2,11,22],.d [31,10,11],.d [11,27,30]],.p 4 [.d [14,8,27]],.p 10 [.p 2 [.d [7,15],.d [7,20],.d [32,23],.d [6,27],.d [12,16]],.p 0 [.d [17,23],.d [27,25],.d [27,18],.d [21,27],.d [9,27]],.p 5 [.d [32,30],.d [0,15],.d [26,27],.d [14,27],.d [24,27]],.p 20 [.d [27,3],.d [15,8],.d [2,30],.d [6,15]],.d [6,31,22]]]],.p 14 [.p 26 [.p 31 [.d [19,6,8],.d [1,0,8],.d [21,1,20],.d [0,1,8],.d [0,1,8]],.p 31 [.d [1,19,5],.d [13,18,20],.d [21,5,20],.p 0 [.d [6,17],.d [13,6],.d [18,6],.d [30,6],.d [5,19]],.p 0 [.d [5,20],.d [13,22],.d [17,18],.d [17,27],.d [5,17]]],.p 1 [.p 12 [.d [18,2],.d [7,18],.d [17,18],.d [8,31],.d [2,16]],.d [12,19,6],.d [31,12,11],.d [22,31,20],.d [31,11,12]],.p 1 [.d [16,18,25],.d [16,19,22],.d [31,16,22],.d [31,16,25],.d [22,31,11]]],.p 19 [.p 29 [.d [24,0,2],.d [16,0,32],.d [4,0,2],.p 0 [.d [17,2],.d [22,2],.d [22,25],.d [30,2],.d [21,30],.d [19,30]],.d [19,20,22]],.p 31 [.d [1,0,20],.d [21,1,20],.d [0,1,20],.d [0,1,20]],.d [24,10,22,25],.d [9,0,24,20],.d [29,0,32,33]],.p 0 [.p 17 [.p 12 [.p 27 [.z,.z,.z,.z,.z],.d [17,22],.d [7,20],.d [2,16],.d [22,26]],.d [12,30,27],.p 25 [.d [27,15],.d [30,3],.d [30,20],.d [20,21],.d [20,34]],.d [21,7,27],.d [31,25,5]],.p 30 [.d [25,22,13],.d [0,20,22],.d [17,5,20],.p 26 [.d [22,16],.d [22,13],.d [5,12]]],.p 30 [.p 22 [.d [5,27],.d [30,17],.d [32,1],.z,.d [26,12]],.d [17,20,18],.d [26,25,16]],.d [22,25,10,23],.d [5,21,31,20],.p 5 [.d [19,27,25],.d [19,22,25],.d [26,10,19],.d [10,19,22]]],.p 4 [.p 29 [.d [19,24,30],.d [24,30,7],.p 16 [.d [30,3],.d [34,21],.d [2,8],.d [8,11],.d [26,6]],.p 30 [.d [20,0],.d [8,10],.d [25,5],.d [0,25],.d [26,0]],.d [19,20,18]]],.p 24 [.d [19,30,2,28],.d [29,34,30,7],.p 1 [.d [18,6,25],.d [19,31,28],.d [6,30,32],.d [26,5,6],.d [6,22,15]],.p 34 [.d [21,16,22],.d [9,30,3],.p 30 [.d [25,8],.d [25,13],.d [5,18],.d [0,12],.d [26,0]]],.p 5 [.d [27,30,15],.p 18 [.d [1,20],.d [26,28],.d [31,13],.d [8,28],.d [22,15]],.d [30,10,23],.p 0 [.d [27,30],.d [22,10],.d [30,21],.d [19,30]],.d [26,0,1]]]],.p 34 [.d [14,29,7,13,22],.p 21 [.p 14 [.d [26,31,3],.d [16,19,22],.p 16 [.d [5,11],.d [29,3],.d [3,8],.d [3,6],.d [26,30]],.d [4,16,18],.d [24,16,22]],.p 0 [.d [13,14,16],.d [14,16,22],.d [13,14,16],.d [13,30,10],.d [13,30,10]],.d [7,13,14,16],.d [13,14,16,22]],.p 14 [.d [26,24,31,3],.p 19 [.d [24,29,2],.d [31,1,3],.d [0,3,32],.p 9 [],.d [29,3,22]],.p 24 [.d [19,2,3],.p 1 [.d [11,5],.d [19,31],.d [6,32],.d [26,6],.d [5,6]],.p 3 [.d [25,22],.d [11,20],.d [16,15],.d [21,8],.d [7,13],.d [15,17]],.d [14,5,3]],.d [4,24,30,3],.p 30 [.d [25,8,28],.d [25,0,28],.d [0,13,20],.d [12,13,28],.d [26,16,28]]],.p 14 [.p 26 [.d [25,31,22],.d [13,5,20],.d [1,12,13],.d [16,1,13]],.p 24 [.d [29,25,2],.d [19,11,13],.d [19,25,5],.d [14,19,15]],.p 25 [.p 3 [.d [11,5],.d [16,33],.d [21,8],.d [7,13],.d [17,5]],.d [30,15,8],.p 30 [.d [20,18],.d [0,20],.d [26,0]],.d [20,13,5],.d [21,20,11]],.p 4 [.d [29,25,18]],.d [24,25,22,28]]],.p 14 [.p 26 [.d [13,19,20,22],.p 19 [.d [29,31,2],.d [1,5,20],.d [14,31,20],.d [31,5,20],.d [29,31,5]],.p 1 [.d [12,18,19],.p 12 [.d [23,7],.d [7,20],.d [17,20],.d [8,23],.d [2,16]],.d [19,31,12],.d [19,22,31],.d [19,31,11]],.p 1 [.d [16,18,19],.d [16,22,23],.d [19,31,16],.d [19,31,16],.d [19,22,31]]],.p 20 [.d [25,3,22,23],.d [25,8,23,24],.d [12,23,24,32],.p 15 [.d [2,7,30],.d [30,32,23],.d [1,10,30],.p 5 [.d [10,30],.d [32,0],.d [0,32],.d [26,1],.d [14,10]],.d [25,34,10]],.d [16,22,23,24],.p 10 [.p 2 [.d [19,27],.d [15,29],.d [29,27],.d [29,23],.d [12,16]],.d [0,29,32],.d [15,23,29],.d [31,29,30],.d [19,0,23]]],.p 19 [.p 24 [.d [34,2,5],.d [29,1,2],.d [34,29,2],.d [29,2,22],.d [14,29,5]],.p 31 [.d [1,13,20],.d [21,0,1],.p 1 [.d [18,10],.d [6,24],.d [23,32],.d [26,23],.d [23,11]],.d [1,17,20]],.p 0 [.d [17,5,20],.d [30,13,10],.d [30,10,18],.p 22 [.d [5,27],.d [30,17],.d [1,32],.d [18,20],.d [26,12]],.d [31,5,21]],.p 29 [.d [34,5,7],.p 6 [.d [16,5],.d [24,1],.d [2,11],.d [31,10],.d [11,23]],.d [4,5,8],.p 10 [.d [2,5],.d [0,33],.d [23,15],.d [5,20],.d [31,5]]]],.p 4 [.p 19 [.d [24,30,2],.d [29,31,1],.d [29,0,8],.p 30 [.d [25,18],.d [0,25],.d [0,8],.d [8,17],.d [26,16]]]],.p 19 [.d [29,30,2,28],.d [24,31,30,28],.d [24,0,20,28],.p 24 [.d [34,30,7],.d [29,1,30],.d [34,29,30],.d [29,5,33]]]]],.p 29 [.p 2 [.p 8 [.d [10,24,25,27],.d [16,3,10,27],.d [3,21,30,10],.d [13,20,26,19],.d [12,33,24,27],.d [18,20,22,19]],.p 32 [.d [22,5,7,19],.d [14,7,8,15],.d [22,19,24,20],.p 19 [.p 1 [.d [24,8],.d [14,26],.d [31,8],.d [24,26],.d [24,6]],.d [9,14,27],.d [10,24,8],.d [9,24,8],.d [29,8,15]],.d [7,19,8,15]],.p 7 [.p 29 [.d [34,12,6],.d [20,34,12],.p 34 [.d [16,11],.d [24,12],.d [9,12],.d [12,15]]],.p 17 [.d [22,24,0],.d [12,24,25],.p 24 [.d [30,1],.d [32,14],.d [34,19],.d [3,19],.d [14,3]],.d [7,21,24],.d [27,24,30]],.p 12 [.d [17,24,8],.d [24,30,33],.d [2,8,24],.d [22,24,26]],.p 12 [.d [17,32,8],.d [32,30,11],.d [2,32,8],.d [22,24,26]],.p 12 [.d [21,22,24],.d [17,21,24],.d [2,17,8],.d [17,8,24]]],.p 20 [.d [15,3,19,30],.p 25 [.d [30,13,19],.d [7,12,19],.d [9,0,24],.p 21 [.d [9,26],.d [8,11],.d [34,16],.d [0,11],.d [7,17]],.d [15,34,19]],.d [15,8,30,19],.p 8 [.d [3,30,6],.d [3,16,19],.d [16,33,13],.p 12 [.d [7,16],.d [16,17],.d [2,30],.d [16,22]],.d [33,16,18]],.d [29,10,8,30]],.p 20 [.d [15,27,3,6],.p 25 [.d [30,27,6],.d [7,12,27],.d [9,0,6],.d [21,27,6],.d [15,34,27]],.d [15,8,27,30],.d [8,27,30,24],.d [29,10,8,27]],.p 12 [.d [7,16,19,25],.p 17 [.d [27,16,0],.d [22,16,13],.d [7,22,16],.d [27,16,24]],.p 16 [.p 8 [.d [25,19],.d [20,30],.d [20,30],.d [20,22]],.d [29,6,30],.d [33,34,21],.p 6 [.d [23,30],.d [33,30],.d [33,1],.d [33,24]],.d [20,26,19]],.p 22 [.d [17,8,0],.d [27,32,8],.d [32,8,1],.d [16,18,19]]]],.p 34 [.p 16 [.p 21 [.d [9,24,26],.d [8,24,7],.d [3,31,0],.p 3 [.d [17,24],.d [17,20],.d [34,11],.d [7,24],.d [24,13]],.p 3 [.d [7,24],.d [11,20],.d [34,7],.d [24,20],.d [7,24]]],.d [29,8,24,7],.p 2 [.d [8,11,10],.p 8 [.d [11,12],.d [3,12],.d [21,12],.d [21,20],.d [12,21]],.p 8 [.d [20,11],.d [3,30],.d [21,13],.d [12,21],.d [21,18]],.d [7,8,24],.d [7,6,8]],.p 6 [.d [8,11,23],.d [8,11,19],.d [1,8,7],.d [2,11,24],.d [11,24,8]],.p 8 [.d [30,11,26],.d [20,11,26],.d [20,21,13],.d [12,21,24],.d [20,21,18]]],.p 3 [.p 7 [.p 2 [.d [8,10],.d [7,20],.d [32,8],.d [27,6],.d [12,16]],.p 2 [.d [20,12],.d [20,12],.d [20,12],.d [16,15]],.p 12 [.d [15,22],.d [17,15],.d [2,16],.d [17,8]],.d [3,15,30],.d [11,32,8],.d [17,21,15]],.p 11 [.d [24,20,1],.d [29,16,7],.p 20 [.d [25,28],.d [7,8],.d [8,15],.d [16,6],.d [29,8]],.d [1,7,8],.d [21,20,28]],.p 16 [.d [29,11,30],.p 2 [.d [12,10],.d [12,15],.d [33,30],.d [7,20],.d [7,20]],.d [6,7,30],.p 20 [.d [8,30],.d [2,12],.d [7,26],.d [29,7]]],.p 21 [.d [9,20,26],.d [20,31,0],.p 17 [.d [0,20],.d [7,25],.d [12,13],.d [3,20],.d [31,20]],.d [11,20,13]],.p 8 [.p 25 [.d [30,13],.d [7,28],.d [9,0],.d [21,11],.d [34,15]],.d [20,13,26],.d [20,28,30],.d [20,18,22]],.p 8 [.p 7 [.d [2,13],.d [20,2],.d [12,13],.d [11,17],.d [21,13]],.d [20,17,26],.d [13,20,17],.d [13,20,17]]],.p 9 [.d [21,24,26,20],.d [24,7,8,27],.d [24,0,7,8],.d [19,7,8,23]],.p 24 [.p 11 [.d [3,1,30],.d [29,16,1],.d [6,8,15],.d [6,7,8],.d [21,1,15]],.p 14 [.d [1,7,8],.d [9,7,8],.d [19,5,7],.p 4 [],.d [24,19,30]],.p 5 [.p 22 [.d [17,32],.d [17,32],.d [1,27],.d [32,30],.d [12,32]],.d [0,7,8],.d [0,7,8],.d [15,30,28],.d [1,30,7],.d [14,7,8]],.p 14 [.d [1,7,8],.d [9,15,8],.d [5,7,8],.p 4 []]]],.p 16 [.p 3 [.p 6 [.d [11,23,30],.d [19,1,25],.d [24,1,33],.d [2,11,30],.d [11,31,10],.p 16 [.d [34,20],.d [2,11],.d [11,20]]],.p 20 [.d [8,25,6],.d [2,30,28],.d [33,15,30],.p 16 [.d [34,11],.d [2,12],.d [26,28]],.d [29,6,30]],.p 8 [.d [11,33,13],.d [20,11,26],.d [20,11,13],.d [20,11,13]],.p 34 [.d [16,21,24],.d [9,11,13],.p 11 [.d [15,25],.d [24,6],.d [24,1],.d [21,24]]],.p 7 [.d [2,11,28],.d [2,11,28],.d [12,20,11],.p 20 [.d [8,25],.d [15,30],.d [16,33],.d [29,6]],.d [11,17,20]],.d [11,13,17,20]],.p 34 [.p 24 [.p 11 [.d [8,1],.d [3,1],.d [3,30],.d [3,1]],.d [3,6,14],.d [3,6,5],.d [14,3,6]],.p 9 [.p 8 [.d [26,6],.d [21,3],.d [20,30],.d [13,26],.d [13,26]],.d [21,14,6],.d [21,6,30],.d [19,21,20]],.p 8 [.d [21,6,15],.d [3,30,6],.d [13,21,20],.d [21,12,33],.d [21,18,20]]],.p 2 [.d [8,11,10,27],.d [7,8,6,15],.p 7 [.p 12 [.d [8,11],.d [17,11],.d [8,17]],.d [3,6,30],.d [32,8,6],.d [11,17,8]],.d [12,11,20,23],.d [12,11,20,27]],.p 8 [.p 20 [.p 3 [.p 33 [.z,.z,.z,.z,.z],.d [8,11],.d [34,11],.d [11,28],.d [11,13]],.d [2,12,11],.p 11 [.d [3,15],.d [6,24],.d [7,33],.d [33,1],.d [15,21]],.d [29,10,11]],.p 21 [.d [9,3,26],.d [3,30,31],.p 3 [.d [20,11],.d [7,30],.d [34,11],.d [11,17],.d [7,30]],.p 3 [.d [20,30],.d [11,25],.d [34,24],.d [7,28],.p 17 [.z,.z,.z,.z]]],.p 11 [.d [3,26,33],.d [6,24,13],.d [7,13,26],.d [1,13,15],.p 21 [.d [9,30],.d [26,13],.d [7,26]]],.p 12 [.d [20,2,11],.d [7,25,33],.p 17 [.d [11,0],.d [3,13],.d [7,21],.d [22,11]],.d [22,26,11]],.p 11 [.d [3,33,18],.d [6,24,18],.d [7,18,22],.d [1,30,15],.d [21,18,22]]],.p 6 [.p 8 [.d [30,11,26],.d [20,21,13],.d [20,11,13],.d [12,11,23],.d [20,26,11]],.d [8,11,19,31],.p 24 [.d [19,1,8],.d [34,1,3],.p 1 [.d [8,23],.d [14,8],.d [26,20],.d [8,15],.d [11,26]],.d [14,8,28]],.p 2 [.d [11,8,10],.d [11,8,27],.d [7,8,27],.d [11,20,23]],.d [11,8,31,10]]],.p 8 [.p 20 [.p 3 [.p 11 [.d [24,6],.d [34,16],.d [7,10],.d [1,10],.d [21,25]],.d [8,16,10],.d [8,21,10],.d [34,24,10],.p 7 [.d [2,28],.d [20,2],.d [12,25],.d [11,28],.d [17,21]],.d [13,17,10]],.p 2 [.p 7 [.d [2,15],.d [17,32],.d [12,25],.d [12,25],.d [12,25]],.d [10,12,32],.p 7 [.d [10,17],.d [12,25],.d [12,25],.d [12,25]],.d [7,6,27],.d [7,16,10]],.p 15 [.p 2 [.d [7,10],.d [7,23],.d [7,6],.d [7,16]],.d [10,25,28],.p 11 [.d [3,25],.d [24,6],.d [34,16],.d [7,1],.d [21,1]],.d [24,5,25],.p 34 [.d [11,16],.d [24,3],.d [9,13]]],.p 16 [.d [8,6,25],.d [34,6,21],.p 2 [.d [12,6],.d [7,10],.d [10,12],.d [10,12]],.d [30,6,26]]],.p 16 [.d [34,11,30,10],.p 2 [.d [12,3,27],.d [7,10,30],.d [20,7,30],.d [12,10,3],.d [12,6,27]],.p 20 [.p 6 [.d [25,10],.d [19,25],.d [11,24],.d [2,25],.d [25,31]],.d [2,12,3],.d [3,6,15]],.p 26 [.d [9,21,10],.d [14,31,3],.p 8 [.d [21,10],.d [12,3],.d [3,22]],.d [1,3,5],.d [12,3,10]]],.p 3 [.p 20 [.d [2,21,30],.d [21,30,33],.d [16,6,15]],.p 11 [.d [24,6,21],.d [16,34,33],.d [21,30,33],.d [21,1,15],.p 25 [.d [33,0],.d [7,30],.d [9,30],.d [34,15]]],.d [34,24,30,10],.p 7 [.d [2,15,21],.d [20,2,21],.d [12,25,28],.d [11,28,30],.p 17 [.d [22,28],.d [12,28],.p 3 [],.d [30,27]]],.p 17 [.d [21,22,10],.d [7,25,10],.d [12,21,10],.d [7,30,10],.d [21,30,27]]],.p 13 [.d [25,26,10,18],.p 30 [.d [18,0,26],.p 12 [.d [20,2],.d [7,25],.d [8,17],.d [16,2],.d [17,10]],.p 5 [.d [22,14],.d [0,14],.d [14,23],.d [10,14],.d [10,24]],.p 16 [.d [34,21],.d [12,10],.d [20,6]]],.d [34,9,30,10],.p 3 [.d [20,25,30],.d [30,11,33],.d [34,24,30],.d [30,7,28]],.p 30 [.p 0 [.d [17,23],.d [26,27],.d [21,23],.d [9,25],.d [23,5]],.d [17,18,26],.p 18 [.d [5,14],.p 4 [],.d [8,14],.d [14,23]],.d [16,18,10]]],.p 12 [.p 20 [.d [3,2,25],.p 2 [.d [10,7],.d [30,32],.d [33,7],.d [7,15],.d [12,16]],.d [16,33,7]],.p 7 [.d [2,17,25],.d [3,30,10],.d [11,17,32],.d [21,30,33]],.p 17 [.d [33,0,27],.d [3,13,22],.d [7,21,22],.d [22,33,31]],.p 16 [.d [34,2,21],.d [20,2,30],.p 2 [.d [26,33],.d [7,26],.d [26,10],.d [6,26]]],.p 22 [.d [17,26,33],.d [26,27,33],.d [26,32,33],.p 8 []]],.p 18 [.p 22 [.d [17,0,1],.d [27,30,1],.d [12,1,10],.d [30,32,23],.d [12,26,10]],.p 22 [.p 17 [.d [12,25],.d [12,30],.d [3,13],.d [7,21],.d [5,31]],.p 0 [.d [30,13],.d [5,23],.d [21,10],.d [9,25],.p 19 [.z,.z,.z,.z,.z]],.d [30,12,10],.d [0,1,32],.d [12,26,0]],.p 13 [.p 0 [.d [17,23],.d [22,25],.d [21,22],.d [9,22],.d [22,23]],.d [30,34,9],.d [30,3,23],.p 30 [.d [12,10],.d [22,14],.d [16,22]]],.p 4 [],.p 30 [.d [13,0,28],.d [12,28,32],.d [14,22,10],.d [16,22,28]]]],.p 19 [.p 6 [.p 20 [.d [1,3,25],.p 25 [.d [30,1],.d [7,1],.d [9,0],.d [11,23],.d [34,15]],.d [2,8,30],.d [33,10,30],.d [6,16,23]],.d [24,11,20,31],.p 1 [.d [2,28,8],.d [2,14,26],.d [2,22,31],.d [26,2,5],.d [11,2,31]],.p 1 [.p 10 [.d [2,27],.d [20,28],.d [23,5],.d [23,28],.d [19,20]],.d [31,10,14],.p 10 [.d [2,22],.d [23,20],.d [28,5],.d [15,22],.d [19,20]],.p 26 [.d [31,9],.d [10,18],.d [22,10],.d [16,10]],.d [11,10,8]],.p 16 [.d [1,3,30],.d [34,11,8],.d [2,1,8],.p 33 [.d [11,3],.d [20,10],.d [2,1],.d [12,1]]]],.p 9 [.d [14,20,21,27],.p 14 [.d [26,31,20],.d [19,24,20],.p 20 [.d [0,3],.d [30,27],.d [25,2],.d [25,8],.d [6,16]],.p 4 [],.d [24,20,0]],.d [34,14,20,13],.p 19 [.d [24,20,23],.d [14,0,20]]],.p 14 [.d [24,20,26,32],.p 24 [.d [1,6,8],.d [34,20,5],.p 20 [.d [3,25],.d [30,15],.d [2,8],.d [8,10],.d [6,15]],.d [14,5,20]],.p 4 [],.p 20 [.d [30,3,15],.p 25 [.d [30,13],.d [7,33],.d [9,0],.p 11 [.z,.z,.z,.z,.z],.d [34,15]],.d [30,2,8],.d [30,8,10],.d [6,16,32]]],.p 10 [.p 2 [.d [7,27,8],.d [7,27,8],.d [20,32,0],.d [6,32,0],.d [12,16,27]],.p 20 [.d [3,5,23],.d [25,5,23],.d [2,8,30],.d [10,8,30],.d [6,16,5]],.p 0 [.d [27,20,28],.d [5,20,13],.p 20 [.d [25,3],.d [30,25],.d [2,8],.d [10,8],.d [6,15]],.d [5,20,21],.d [9,5,20]],.p 0 [.d [27,15,8],.p 15 [.d [20,3],.d [2,32],.d [1,25],.d [24,5],.d [34,8]],.p 5 [.d [27,22],.d [1,8],.d [14,30],.d [24,8]],.d [30,15,21],.d [9,30,15]],.p 6 [.d [20,0,23],.d [24,20,33],.d [2,27,8],.p 16 [.d [0,3],.d [33,34],.d [2,0],.d [33,0]]]],.p 9 [.d [20,21,26,23],.p 0 [.d [17,20,23],.p 20 [.d [25,3],.d [25,30],.d [2,8],.d [10,8],.d [6,16]],.d [20,5,18],.p 10 [.d [27,30],.d [30,15],.d [5,25],.d [5,6]],.d [21,30,31]],.p 34 [.d [16,21,23],.d [24,20,13],.p 20 [.d [3,23],.d [15,13],.d [25,2],.d [25,10],.d [16,25]]]]]],.p 14 [.p 26 [.p 9 [.d [14,21,1,20],.p 21 [.d [8,0,1],.d [34,16,0],.p 31 [.d [19,6],.d [1,13],.d [1,10],.d [1,17]],.d [0,1,7],.d [0,11,20]],.d [34,1,13,20],.d [19,21,18,20]],.p 8 [.p 31 [.d [6,13,19],.p 18 [.d [25,28],.d [1,30],.d [8,1],.d [1,23]],.d [21,1,0],.d [1,13,10],.p 1 [.d [18,13],.d [6,13],.d [13,22],.d [26,13],.d [11,13]]],.p 16 [.d [29,30,31],.d [21,34,20],.d [12,31,3],.d [6,30,3],.d [26,20,31]],.d [21,3,30,1],.d [12,13,33,1],.p 18 [.d [13,20,22],.d [1,13,20],.d [30,1,20],.d [13,31,20]]],.p 18 [.p 1 [.d [5,6,19],.d [31,5,11],.d [31,22,20],.d [31,11,5]],.p 31 [.d [1,0,20],.d [18,13,20],.p 21 [.d [8,13],.d [34,16],.d [17,20],.d [11,20]],.p 0 [.d [6,17],.d [13,30],.d [5,23],.d [9,6],.d [6,19]],.p 0 [.d [22,20],.d [13,30],.d [5,17],.d [9,17],.d [10,17]]],.p 5 [.d [13,22,20],.p 0 [.d [22,13],.d [10,25],.d [31,13],.d [9,30],.d [13,30]],.d [23,10,30],.d [14,23,20],.d [23,30,15]],.p 8 [.d [31,5,25],.d [30,31,20],.d [13,21,5],.d [30,31,20]],.p 31 [.d [1,5,19],.d [21,0,28],.p 5 [.d [22,6],.d [0,23],.d [6,30],.d [14,10],.d [10,28]],.d [5,17,20]]],.p 1 [.p 12 [.d [22,31,2],.d [7,20,22],.d [17,20,23],.d [8,31,28],.d [22,2,16]],.d [18,12,6,19],.d [18,6,12,24],.p 18 [.d [31,5,12],.d [12,13,32],.d [22,31,8],.d [31,12,28]],.d [18,11,12,15]],.p 1 [.p 16 [.d [8,31,28],.d [29,31,11],.d [21,34,20],.d [12,31,28],.p 6 [.d [31,33],.d [1,23],.d [1,31],.d [31,2],.d [23,28]]],.p 18 [.d [30,16,19],.d [31,13,16],.d [8,22,6],.d [16,28,19]],.p 18 [.d [30,31,16],.d [6,13,24],.d [31,8,22],.d [31,16,28]],.p 18 [.d [22,31,16],.d [22,13,16],.d [31,8,32],.d [22,31,16]],.p 18 [.d [30,31,11],.d [11,13,15],.d [22,31,8],.d [31,11,15]]]],.p 9 [.d [26,21,19,20,27],.p 0 [.d [17,18,19,20],.d [27,18,19,20],.p 25 [.d [27,3,15],.d [30,8,27],.d [17,20,5],.d [20,21,27],.d [20,34,27]],.d [30,18,27,19],.p 21 [.d [30,31,3],.d [30,31,34],.d [17,18,19],.d [30,31,11]],.p 30 [.p 8 [.d [10,16],.d [21,3],.d [26,13],.d [18,10],.d [22,10]],.d [17,22,10],.d [14,5,25],.d [26,25,10]]],.p 34 [.p 29 [.p 2 [.d [7,10],.d [27,15],.d [12,27],.d [7,20],.d [7,20],.d [7,27]],.d [16,19,7],.d [19,7,13],.d [20,24,13]],.d [21,16,18,19],.d [24,3,18,27],.d [25,18,19,27]],.p 18 [.d [1,20,27,28],.p 0 [.d [17,23,20],.p 30 [.d [8,23],.d [17,22],.d [14,25],.d [26,25]],.p 27 [.d [5,22],.d [32,20],.d [2,10],.d [23,10],.d [17,31]],.d [21,23,5],.d [19,23,5]],.p 26 [.d [1,5,8],.p 8 [.d [12,13],.d [30,20],.d [21,30],.d [13,20],.d [18,12]],.p 8 [.d [30,16],.d [13,20],.d [16,3],.d [12,13],.d [18,16]]],.p 13 [.p 0 [.d [31,22],.d [23,31],.d [21,27],.d [31,25]],.d [8,21,27],.d [30,31,3],.d [23,30,31]],.p 8 [.d [23,22,25],.d [23,30,20],.d [13,21,20],.d [23,30,20]],.p 23 [.d [30,6,32],.d [0,28,20],.d [28,30,2],.d [13,28,20]]]],.p 19 [.p 29 [.p 24 [.d [34,1,2],.d [2,3,18],.d [34,2,5],.d [14,34,2]],.p 16 [.d [8,2,11],.d [34,21,2],.d [11,12,18],.d [2,11,18],.d [26,2,11]],.p 2 [.p 27 [.d [17,0],.d [22,5],.d [2,6],.p 13 [.z,.z,.z,.z,.z,.z],.d [17,31]],.d [7,10,18],.d [7,20,18],.d [32,10,30],.d [27,6,18],.d [12,16,32]],.p 19 [.d [1,20,31],.p 10 [.d [20,27],.d [2,5],.d [0,2],.d [0,2],.d [6,31]],.d [9,20,18]]],.p 1 [.d [24,31,20,32],.p 18 [.d [31,5,11],.d [26,8,11],.d [13,11,20],.d [8,31,22],.d [31,28,30]],.p 24 [.d [29,34,18],.d [34,6,18],.d [6,18,15],.d [14,6,18]],.d [24,26,6,32],.p 24 [.d [29,34,18],.d [34,6,18],.p 5 [.d [22,6],.d [32,6],.d [18,0],.d [15,18],.d [14,18]],.d [14,6,15]]],.p 24 [.d [29,34,0,7],.p 1 [.d [6,0,32],.p 6 [.d [18,10],.d [29,16],.d [2,11],.d [31,11],.d [16,10]],.d [26,6,32],.d [6,18,15]],.d [34,0,3,32],.p 0 [.d [17,5,20],.d [5,13,20],.p 10 [.d [27,15],.d [0,5],.d [5,20],.d [32,33],.d [6,15],.d [29,15]],.d [30,18,15],.d [5,31,20],.d [9,5,18]],.d [14,0,20,28]],.p 9 [.d [26,31,24,20],.d [0,24,20,32],.d [34,13,20,32]],.p 29 [.d [34,7,18,33],.p 24 [.p 1 [.d [16,23],.d [16,18],.d [26,32],.d [11,18]],.d [34,6,3],.d [6,11,5],.d [14,6,11]],.p 24 [.d [1,6,30],.d [34,10,3],.p 10 [.d [2,5],.d [0,23],.d [32,30],.d [5,20],.d [6,5]],.d [14,10,18]]]],.p 5 [.p 22 [.d [17,32,0,20],.p 17 [.d [27,30,7],.d [12,27,30],.d [12,27,30],.d [12,30,31]],.p 27 [.d [32,1,10],.p 1 [.d [2,6],.d [19,18],.d [2,18],.d [5,6],.d [6,2]],.d [1,13,20],.d [17,1,20]],.p 27 [.d [8,2,10],.d [32,8,6],.d [32,8,23],.d [17,32,8]],.p 12 [.d [26,27,7],.d [17,26,32],.p 8 [.d [30,27],.d [20,26],.d [20,26],.d [20,27]],.d [26,27,20]]],.p 30 [.p 8 [.d [16,0,3],.p 3 [.d [20,21],.d [21,33],.d [34,0],.d [21,28],.p 17 [.z,.z,.z,.z,.z]],.d [18,26,0],.d [12,33,0],.d [18,22,25]],.p 20 [.p 3 [.d [11,13],.d [8,16],.d [8,21],.p 34 [.z,.z,.z,.z],.d [13,28],.d [17,15]],.d [25,2,13],.d [25,10,13],.d [25,16,13],.d [25,29,10]],.p 22 [.p 27 [.d [32,12],.d [2,6],.d [12,13],.d [17,20]],.d [0,17,32],.d [0,8,17],.d [0,17,26]],.p 26 [.d [9,16,31],.d [8,0,20],.d [5,1,16],.p 22 [.d [12,27],.d [0,1],.d [8,18]]]],.p 0 [.p 22 [.d [30,27,12],.d [17,32,1],.d [17,8,10],.d [12,18,27]],.p 30 [.d [8,10,23],.d [22,17,20],.d [26,16,25]],.p 18 [.d [1,21,10],.d [26,8,23],.p 13 [.d [8,10],.d [9,34],.d [17,3],.d [23,27]],.d [22,8,23],.d [23,31,32]],.d [9,18,25,10],.p 19 [.d [29,18,2],.d [31,1,20],.d [9,18,20],.d [29,18,33]]],.p 10 [.p 27 [.d [0,22,2],.p 32 [.d [2,18],.d [22,1],.d [7,15],.d [15,6]],.d [32,23,20],.d [17,32,31]],.p 18 [.p 1 [.d [19,31],.d [6,24],.d [32,22],.d [5,26],.d [15,11]],.d [26,8,28],.p 23 [.d [13,31],.d [28,2],.d [9,19],.d [27,28]],.d [8,22,28],.p 32 [.d [15,2],.d [22,1],.d [7,11]]],.p 15 [.d [18,3,6],.d [32,20,31],.p 20 [.d [30,1],.d [2,1],.d [1,16],.d [10,29]],.d [5,20,18],.d [20,34,18]],.d [0,19,15,18],.p 29 [.d [19,2,18],.d [24,18,7],.d [6,15,18],.d [19,15,18]]],.p 26 [.d [9,1,21,20],.p 1 [.p 18 [.d [31,8],.d [22,23],.d [8,23]],.d [19,31,8],.d [6,8,24],.d [22,32,13],.d [8,11,15]],.p 18 [.d [22,23,20],.d [1,23,12],.p 1 [.d [31,8],.d [8,6],.d [22,8],.d [8,11]],.d [22,28,20]],.p 30 [.d [8,1,25],.d [0,18,16],.p 22 [.d [0,12],.d [12,18],.d [8,1]]]],.p 15 [.p 18 [.d [1,23,3],.d [26,8,24],.d [23,24,31],.d [8,22,24],.d [28,32,25]],.p 32 [.d [10,27,18],.d [1,22,2],.d [2,18,11],.p 2 [.d [19,7],.d [24,12],.d [7,20],.d [27,7],.d [7,20]]],.d [10,18,24,33],.p 1 [.d [20,23,24],.d [18,19,20],.p 18 [.d [26,20],.d [20,23],.d [8,22],.d [32,20]],.d [32,20,22]],.p 20 [.d [30,34,8],.d [25,34,2],.d [25,34,18],.d [10,25,29]]]],.p 24 [.p 19 [.d [29,1,30,31],.d [29,30,2,28],.d [9,29,30,2],.p 30 [.d [8,2,25],.d [0,20,13],.d [0,20,28],.p 12 [.d [17,18],.d [20,2],.d [8,17],.d [17,20],.d [2,17]],.d [26,16,28]]],.p 29 [.d [34,30,6,7],.d [34,30,7,10],.d [19,34,20,18]],.p 1 [.p 30 [.d [8,6,25],.d [20,0,11],.d [18,0,20],.p 12 [.d [2,17],.d [7,20],.d [8,17],.d [2,17],.d [17,20]],.d [26,16,23]],.d [19,18,11,20],.p 6 [.d [18,11,20],.d [29,28,16],.d [28,2,22],.d [28,31,22],.d [16,28,22]],.p 26 [.d [9,31,5],.d [5,6,8],.d [18,6,12],.p 18 [.d [30,6],.d [31,5],.d [22,8],.d [5,6]]],.p 6 [.p 18 [.d [5,20],.d [26,8],.d [30,31],.d [8,22],.d [28,23]],.d [29,11,18],.d [28,2,30],.d [28,31,30],.p 16 [.d [28,8],.d [11,34],.d [2,28],.d [26,28]]]],.p 34 [.p 11 [.d [16,21,18],.d [29,3,6],.d [16,7,18],.d [1,16,21],.d [16,28,25]],.p 9 [.d [21,26,20],.p 30 [.d [8,0],.d [20,18],.d [25,5],.d [0,25],.d [26,0]],.d [19,30,3]],.p 30 [.p 8 [.d [16,15],.d [21,13],.d [3,26],.d [3,12],.d [3,22]],.d [13,20,0],.p 25 [.d [0,28],.d [20,0],.d [9,20],.d [0,11]],.p 25 [.d [12,18],.d [20,3],.d [9,0],.d [11,12]],.d [16,25,26]]],.p 5 [.p 22 [.d [17,32,0],.d [17,32,20],.d [1,27,30],.d [27,30,15],.d [12,26,27]],.p 0 [.d [22,27,15],.d [30,13,15],.d [5,20,23],.p 21 [.d [9,26],.d [31,3],.d [34,31],.d [17,15],.d [11,31]],.d [9,25,28],.p 19 [.d [1,31],.d [9,10],.d [29,15]]],.p 30 [.d [0,8,15],.p 18 [.d [1,20],.d [8,26],.d [20,28],.d [8,22],.d [13,32]],.d [0,12,18],.d [0,26,16]],.p 30 [.d [8,10,25],.d [0,18,20],.p 22 [.d [0,27],.d [1,17],.d [8,17],.d [17,18]],.d [26,10,16]],.p 1 [.d [26,15,23],.d [19,18,30],.d [18,30,15],.d [18,30,11]]]]]]
theorem checkRoot1 : check rows masks syndrome logical 7 1074790416 8 34359738368 tree1 = true := by
  decide +kernel

private theorem rowFinite : ∀ (i : Fin 70) (r : Fin 35),
    (rows r.val).contains i.val = (syndrome i.val).testBit r.val := by
  decide +kernel

private theorem maskFinite : ∀ (i : Fin 70) (r : Fin 35),
    (rows r.val).contains i.val = (masks r.val).testBit i.val := by
  decide +kernel

private theorem synBound : ∀ i : Fin 70, baseSyn i.val < 2 ^ 35 := by decide +kernel
private theorem logBound : ∀ i : Fin 70, logical i.val < 2 ^ 6 := by decide +kernel


private theorem fullBound : ∀ i : Fin 70, syndrome i.val < 2 ^ 35 := synBound
private theorem syndromeZero (s : Finset Nat) (_h : ∀ i ∈ s, i < 70) :
    foldBits syndrome s = 0 ↔ foldBits baseSyn s = 0 := Iff.rfl

private theorem rowCorrect (i : Fin 70) (r : Nat) :
    i.val ∈ rows r ↔ (syndrome i.val).testBit r = true := by
  by_cases hr : r < 35
  · rw [← rowFinite i ⟨r, hr⟩, List.contains_iff_mem]
  · have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 35 ≤ r
      omega)
    have hb : (syndrome i.val).testBit r = false :=
      Nat.testBit_lt_two_pow ((fullBound i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [rows, ha, hb]

private theorem maskCorrect (i : Fin 70) (r : Nat) :
    (masks r).testBit i.val = true ↔ i.val ∈ rows r := by
  by_cases hr : r < 35
  · rw [← maskFinite i ⟨r, hr⟩, List.contains_iff_mem]
  · have ha : rowsData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 35 ≤ r
      omega)
    have hb : masksData[r]? = none := Array.getElem?_eq_none_iff.mpr (by
      change 35 ≤ r
      omega)
    simp [rows, masks, ha, hb]

private theorem checkCoefficients : ∀ (r : Fin 35) (i : Fin 70),
    maskRow (checks r) i = bitZ ((baseSyn i.val).testBit r.val) := by
  have he : (fun r => maskRow (checks r)) =
      (fun r i => bitZ ((baseSyn (i : Fin 70).val).testBit (r : Fin 35).val)) := by
    apply matrixByEntries
    decide +kernel
  exact fun r i => congrFun (congrFun he r) i

private theorem logCoefficients : ∀ (r : Fin 6) (i : Fin 70),
    maskRow (logs r) i = bitZ ((logical i.val).testBit r.val) := by
  have he : (fun r => maskRow (logs r)) =
      (fun r i => bitZ ((logical (i : Fin 70).val).testBit (r : Fin 6).val)) := by
    apply matrixByEntries
    decide +kernel
  exact fun r i => congrFun (congrFun he r) i

private theorem checked_lower (v : Fin 70 → ZMod 2) (ha : v 0 ≠ 0 ∨ v 35 ≠ 0)
    (hw : weight v < 9) (hs : ∀ r, maskRow (checks r) ⬝ᵥ v = 0)
    (hl : ∃ r, maskRow (logs r) ⬝ᵥ v ≠ 0)
    (hmin : ∀ w : Fin 70 → ZMod 2, weight w < weight v →
      (∀ r, maskRow (checks r) ⬝ᵥ w = 0) →
      ¬ (∃ r, maskRow (logs r) ⬝ᵥ w ≠ 0)) : False := by
  rcases ha with ha | ha
  · exact reducedLower checks logs rows masks syndrome baseSyn logical rowCorrect maskCorrect syndromeZero checkCoefficients
      logCoefficients synBound logBound 0 7 tree0 checkRoot0 v ha (by omega) hs hl hmin
  · exact reducedLower checks logs rows masks syndrome baseSyn logical rowCorrect maskCorrect syndromeZero checkCoefficients
      logCoefficients synBound logBound 35 7 tree1 checkRoot1 v ha (by omega) hs hl hmin

theorem _root_.solution : HasParameters q70A q70B 70 6 9 := by
  apply distanceCertificate q70A q70B 70 6 9 32 rfl rfl (by decide) (by decide) checks logs
  · rw [matchX]
    exact rank_matX
  · exact matchX.trans matchChecks
  · rw [matchZ]
    exact orthogonal
  · rw [← Matrix.rank_submatrix _ finSumFinEquiv.symm (Equiv.refl (Fin 70)), matchFull, rank_matFull]
  · exact checked_lower
  · refine ⟨binaryRow 664083930146718876675, ?_, ⟨1, ?_⟩, ?_⟩ <;> decide +kernel

end BBCode

