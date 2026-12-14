-- Prove2me | solution 1 for SimpleOmega94.compression_step2_gadgets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T20:36:38.451687+00:00
-- url     : https://prove2.me/submissions/521e876c-46bc-4139-9ebb-486bad6cd505

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_ba.hex_26.Thm_SimpleOmega94_sorting_and_batched_lookup
import Theorems.hex_a0.hex_24.Thm_SimpleOmega94_compression_prep
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94.Step2Gadgets

/-! ## Section 1: Core modular compilation, base-change, and bit-vector utilities -/

private def singleVertNet {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    TensorNet K d where
  numVerts := 1
  numIntEdges := 0
  deg := fun _ => d
  wire := fun _ p => Sum.inr p
  int_deg_le_two := fun e => Fin.elim0 e
  ext_deg_le_one := fun b => by
    refine le_trans (Finset.card_le_one.mpr ?_) le_rfl
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sum.inr.injEq] at hx hy
    cases x with | mk vx px =>
    cases y with | mk vy py =>
    have h1 : vx = vy := Subsingleton.elim _ _
    subst h1; exact Sigma.ext rfl (heq_of_eq (hx.trans hy.symm))
  table := fun _ => f

private lemma singleVertNet_eval {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K)
    (x : Fin d → Bool) :
    (singleVertNet d f).eval x = f x := by
  unfold TensorNet.eval singleVertNet
  rw [Fintype.sum_unique, Fin.prod_univ_one]
  rfl

private lemma singleVertNet_isTrivalent {K : Type} [Field K] {d : ℕ} (hd : d ≤ 3)
    (f : (Fin d → Bool) → K) :
    (singleVertNet d f).isTrivalent := fun _ => hd

private lemma singleVertNet_size {K : Type} [Field K] (d : ℕ) (f : (Fin d → Bool) → K) :
    (singleVertNet d f).size = 1 + d := rfl

private lemma netVol_le_of_exists {K : Type} [Field K] {n : ℕ} {U : (Fin n → Bool) → K}
    (N : TensorNet K n) (hT : N.isTrivalent) (hE : N.eval = U) :
    netVol K U ≤ N.size :=
  Nat.sInf_le ⟨N, hT, hE, rfl⟩

/-- Compile a trivalent modular network (zero seat tables) using `compression_prep` Part (3). -/
private lemma compileTrivModNet {K : Type} [Field K] {nExt : ℕ}
    (IntVar Mod : Type) [Fintype IntVar] [Fintype Mod]
    (trivArity : Mod → ℕ)
    (trivNet : ∀ m : Mod, TensorNet K (trivArity m))
    (hTriv : ∀ m : Mod, (trivNet m).isTrivalent)
    (wire : ∀ m : Mod, Fin (trivArity m) → IntVar ⊕ Fin nExt) :
    ∃ N : TensorNet K nExt,
      N.isTrivalent ∧
      (∀ x : Fin nExt → Bool,
        N.eval x =
          ∑ assign : IntVar → Bool,
            ∏ m : Mod, (trivNet m).eval (fun p => Sum.elim assign x (wire m p))) ∧
      N.size ≤ (∑ m : Mod, 3 * (trivNet m).size) + Fintype.card IntVar + nExt := by
  have hP3 := (compression_prep).2.2.1 K nExt 0 Fin.elim0 (fun r => Fin.elim0 r)
    IntVar Mod (fun _ => none) trivArity trivNet hTriv wire
  obtain ⟨N, hdeg, heval, hsz⟩ := hP3
  dsimp only at heval hsz
  refine ⟨N, ?_, ?_, ?_⟩
  · intro v
    rcases hdeg v with h | ⟨r, _⟩
    · exact h
    · exact Fin.elim0 r
  · intro x
    rw [heval x]
    rfl
  · refine le_trans hsz ?_
    have hsum : (∑ m : Mod, ((trivNet m).numVerts + (trivNet m).numIntEdges + 3 * trivArity m)) ≤
        ∑ m : Mod, 3 * (trivNet m).size := by
      refine Finset.sum_le_sum fun m _ => ?_
      unfold TensorNet.size
      omega
    omega

/-- Helper: product of `{0, 1}`-valued factors equals `1` iff all factors equal `1`, else `0`. -/
private lemma prod_eq_ite_of_zero_or_one {ι K : Type} [Field K] [Fintype ι]
    (f : ι → K) (h01 : ∀ i, f i = 0 ∨ f i = 1) :
    (∏ i : ι, f i) = if ∀ i, f i = 1 then 1 else 0 := by
  by_cases hall : ∀ i, f i = 1
  · rw [if_pos hall]; exact Finset.prod_eq_one fun i _ => hall i
  · rw [if_neg hall]
    have hex : ∃ i, f i ≠ 1 := not_forall.mp hall
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((h01 i).resolve_right hi)

/-- Sum of an indicator `if x = a then v else 0` over any `Fintype`, independent of `Fintype`/`Decidable` instances. -/
private lemma sum_ite_eq_val {α K : Type} {finst : Fintype α} [AddCommMonoid K]
    (a : α) (v : K) {d : ∀ x : α, Decidable (x = a)} :
    (@Finset.sum α K _ (@Finset.univ α finst) fun x => @ite K (x = a) (d x) v 0) = v := by
  rw [Finset.sum_eq_single a]
  · rw [if_pos rfl]
  · intro x _ hx; rw [if_neg hx]
  · intro h; exact absurd (@Finset.mem_univ α finst a) h

/-- Every finite Boolean-indexed tensor has a trivalent realization (via binary decision tree). -/
private lemma exists_trivalent_any {K : Type} [Field K] (t : ℕ) (f : (Fin t → Bool) → K) :
    ∃ N : TensorNet K t, N.isTrivalent ∧ N.eval = f := by
  let Node := Σ k : Fin (t + 1), (Fin k.1 → Bool)
  let Mod := Unit ⊕ (Σ k : Fin t, (Fin k.1 → Bool) × Bool) ⊕ (Fin t → Bool)
  let rootNode : Node := ⟨0, Fin.elim0⟩
  let childNode (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool) : Node :=
    ⟨⟨k.1 + 1, by omega⟩, Fin.snoc w bit⟩
  let arity : Mod → ℕ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 3) (fun _ => 1))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl ⟨_, _, bit⟩) =>
        singleVertNet 3 (fun a => if a 2 = (a 0 && (a 1 == bit)) then 1 else 0)
    | Sum.inr (Sum.inr z) =>
        singleVertNet 1 (fun a => if a 0 then f z else 1)
  let wire : ∀ m : Mod, Fin (arity m) → Node ⊕ Fin t := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl rootNode
    | Sum.inr (Sum.inl ⟨k, w, bit⟩) => fun q =>
        if q.1 = 0 then Sum.inl ⟨⟨k.1, by omega⟩, w⟩
        else if q.1 = 1 then Sum.inr k
        else Sum.inl (childNode k w bit)
    | Sum.inr (Sum.inr z) => fun _ => Sum.inl ⟨⟨t, by omega⟩, z⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨k, w, bit⟩ | z
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
  obtain ⟨N, hNtriv, hNeval, _⟩ := compileTrivModNet Node Mod arity net hTriv wire
  refine ⟨N, hNtriv, ?_⟩
  funext x
  rw [hNeval x]
  let good : Node → Bool := fun ⟨k, w⟩ => decide (∀ i : Fin k.1, x ⟨i.1, by omega⟩ = w i)
  have hterm : ∀ assign : Node → Bool,
      (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
      if assign = good then f x else 0 := by
    intro assign
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_unique]
    have hroot : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
        if assign rootNode = true then 1 else 0 := singleVertNet_eval 1 _ _
    have hint : (∏ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
        (net (Sum.inr (Sum.inl p))).eval
          (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q))) =
        if ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        then 1 else 0 := by
      have h1 : ∀ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
          (net (Sum.inr (Sum.inl p))).eval
            (fun q => Sum.elim assign x (wire (Sum.inr (Sum.inl p)) q)) =
          if assign (childNode p.1 p.2.1 p.2.2) =
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) then 1 else 0 := by
        intro ⟨k, w, bit⟩
        exact singleVertNet_eval 3 _ _
      simp_rw [h1]
      by_cases hall : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
      · rw [if_pos hall]
        refine Finset.prod_eq_one fun ⟨k, w, bit⟩ _ => if_pos (hall k w bit)
      · rw [if_neg hall]
        have hex : ∃ p : Σ k : Fin t, (Fin k.1 → Bool) × Bool,
            assign (childNode p.1 p.2.1 p.2.2) ≠
              (assign ⟨⟨p.1.1, by omega⟩, p.2.1⟩ && (x p.1 == p.2.2)) := by
          by_contra hno; apply hall; intro k w bit
          by_contra hne; exact hno ⟨⟨k, (w, bit)⟩, hne⟩
        obtain ⟨p, hp⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
    rw [hroot, hint]
    by_cases hgood : assign = good
    · rw [if_pos hgood]; subst hgood
      have hr : good rootNode = true := by simp [good, rootNode]
      have hi : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
          good (childNode k w bit) = (good ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit)) := by
        intro k w bit
        dsimp only [good, childNode]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
        constructor
        · intro h
          refine ⟨fun i => ?_, ?_⟩
          · have := h ⟨i.1, by omega⟩
            simpa [Fin.snoc, i.2] using this
          · have := h ⟨k.1, by omega⟩
            simpa [Fin.snoc] using this
        · rintro ⟨hw, hbit⟩ ⟨i, hi⟩
          by_cases hlt : i < k.1
          · simpa [Fin.snoc, hlt] using hw ⟨i, hlt⟩
          · have heq : i = k.1 := by omega
            subst heq
            simpa [Fin.snoc] using hbit
      rw [if_pos hr, if_pos hi, one_mul, one_mul]
      have hleaf : ∀ z : Fin t → Bool,
          (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
          if z = x then f x else 1 := by
        intro z
        have hstep := singleVertNet_eval 1 (fun a => if a 0 then f z else 1)
          (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p))
        have hgz : good ⟨⟨t, by omega⟩, z⟩ = true ↔ z = x := by
          simp only [good, decide_eq_true_eq]
          constructor
          · intro h; funext i; exact (h i).symm
          · intro h; subst h; intro i; rfl
        have hval : (net (Sum.inr (Sum.inr z))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr z)) p)) =
            if good ⟨⟨t, by omega⟩, z⟩ = true then f z else 1 := hstep
        rw [hval]
        by_cases hzx : z = x
        · subst hzx; rw [if_pos (hgz.mpr rfl), if_pos rfl]
        · rw [if_neg (mt hgz.mp hzx), if_neg hzx]
      simp_rw [hleaf]
      rw [Finset.prod_ite_eq' Finset.univ x (fun _ => f x), if_pos (Finset.mem_univ x)]
    · rw [if_neg hgood]
      by_cases hr : assign rootNode = true
      · by_cases hi : ∀ (k : Fin t) (w : Fin k.1 → Bool) (bit : Bool),
            assign (childNode k w bit) = (assign ⟨⟨k.1, by omega⟩, w⟩ && (x k == bit))
        · exfalso; apply hgood; funext ⟨k, w⟩
          cases k with | mk kv hkv =>
          induction kv with
          | zero =>
            have hw : w = Fin.elim0 := funext fun i => Fin.elim0 i
            subst hw
            simpa [good, rootNode] using hr
          | succ m ih =>
            let w' : Fin m → Bool := fun i => w ⟨i.1, by simp only; omega⟩
            let bit : Bool := w ⟨m, by simp only; omega⟩
            have hsnoc : Fin.snoc w' bit = w := by
              funext ⟨i, hlt⟩
              by_cases h1 : i < m
              · simp [Fin.snoc, w', h1]
              · have : i = m := by omega
                subst this; simp [Fin.snoc, bit]
            have hstep := hi ⟨m, by omega⟩ w' bit
            have heqNode : (⟨⟨m + 1, hkv⟩, w⟩ : Node) = childNode ⟨m, by omega⟩ w' bit := by
              simp only [childNode, hsnoc]
            rw [heqNode, hstep, ih (by omega) w']
            dsimp only [good, childNode]
            rw [Bool.eq_iff_iff]
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            constructor
            · rintro ⟨h1, h2⟩ ⟨i, hlt⟩
              by_cases him : i < m
              · simpa [Fin.snoc, him] using h1 ⟨i, him⟩
              · have : i = m := by omega
                subst this; simpa [Fin.snoc] using h2
            · intro h
              refine ⟨fun i => ?_, ?_⟩
              · simpa [Fin.snoc, i.2] using h ⟨i.1, by omega⟩
              · simpa [Fin.snoc] using h ⟨m, by omega⟩
        · rw [if_neg hi, zero_mul, mul_zero]
      · rw [if_neg hr, zero_mul]
  simp_rw [hterm]
  exact sum_ite_eq_val good (f x)

private lemma netVol_exists_optimal {K : Type} [Field K] {n : ℕ} (U : (Fin n → Bool) → K) :
    ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = netVol K U := by
  obtain ⟨N₀, hT₀, hE₀⟩ := exists_trivalent_any n U
  exact Nat.sInf_mem (s := { s : ℕ | ∃ N : TensorNet K n, N.isTrivalent ∧ N.eval = U ∧ N.size = s })
    ⟨N₀.size, N₀, hT₀, hE₀, rfl⟩

private def mapHomNet {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) : TensorNet K nExt where
  numVerts := N.numVerts
  numIntEdges := N.numIntEdges
  deg := N.deg
  wire := N.wire
  int_deg_le_two := N.int_deg_le_two
  ext_deg_le_one := N.ext_deg_le_one
  table := fun v a => ι (N.table v a)

private lemma mapHomNet_eval {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (N : TensorNet k nExt) (x : Fin nExt → Bool) :
    (mapHomNet ι N).eval x = ι (N.eval x) := by
  unfold TensorNet.eval mapHomNet
  simp only [map_sum, map_prod]

private lemma netVol_baseChange {k K : Type} [Field k] [Field K] {nExt : ℕ}
    (ι : k →+* K) (U : (Fin nExt → Bool) → k) (U' : (Fin nExt → Bool) → K)
    (hU : ∀ x, U' x = ι (U x)) :
    netVol K U' ≤ netVol k U := by
  obtain ⟨N, hT, hE, hsz⟩ := netVol_exists_optimal U
  have hE' : (mapHomNet ι N).eval = U' := by
    funext x; rw [mapHomNet_eval, hE, hU]
  calc netVol K U' ≤ (mapHomNet ι N).size := netVol_le_of_exists _ hT hE'
    _ = N.size := rfl
    _ = netVol k U := hsz

private lemma bitsToNat_testBit {m : ℕ} (b : Fin m → Bool) (i : Fin m) :
    Nat.testBit (bitsToNat b) i.1 = b i := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    set lo : ℕ := ∑ j : Fin m, if b j.castSucc then 2 ^ (j.castSucc : Fin (m + 1)).1 else 0
    have hlo_eq : lo = bitsToNat (fun j : Fin m => b j.castSucc) := rfl
    have hlo_lt : lo < 2 ^ m := hlo_eq ▸ bitsToNat_lt _
    by_cases hi : i.1 < m
    · have hcast : i = Fin.castSucc ⟨i.1, hi⟩ := Fin.ext rfl
      rw [hcast]
      by_cases hlast : b (Fin.last m) = true
      · simp only [hlast, ↓reduceIte, Fin.val_last]
        have hdiv : (lo + 2 ^ m) / 2 ^ i.1 = lo / 2 ^ i.1 + 2 ^ (m - i.1) := by
          have hm : 2 ^ m = 2 ^ (m - i.1) * 2 ^ i.1 := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi)]
          rw [hm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
        have heven : 2 ^ (m - i.1) % 2 = 0 := by
          have hsub : m - i.1 = (m - i.1 - 1) + 1 := by omega
          rw [hsub, pow_succ]; omega
        have hval : (Fin.castSucc ⟨i.1, hi⟩ : Fin (m + 1)).1 = i.1 := rfl
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hval, hdiv]
        have hmod : (lo / 2 ^ i.1 + 2 ^ (m - i.1)) % 2 = (lo / 2 ^ i.1) % 2 := by omega
        have htb : Nat.testBit lo i.1 = b (Fin.castSucc ⟨i.1, hi⟩) := by
          rw [hlo_eq]; exact ih (fun j => b j.castSucc) ⟨i.1, hi⟩
        rw [← htb, Nat.testBit, Nat.shiftRight_eq_div_pow]
        rw [Nat.and_comm 1 _, Nat.and_one_is_mod, Nat.and_comm 1 _, Nat.and_one_is_mod, hmod]
      · have hlf : b (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, add_zero]
        rw [hlo_eq]; exact ih (fun j => b j.castSucc) ⟨i.1, hi⟩
    · have him : i.1 = m := by omega
      have hlast_eq : i = Fin.last m := Fin.ext him
      rw [hlast_eq]
      by_cases hlast : b (Fin.last m) = true
      · simp only [hlast, ↓reduceIte, Fin.val_last]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hdiv : (lo + 2 ^ m) / 2 ^ m = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo_lt]
        simp [hdiv]
      · have hlf : b (Fin.last m) = false := Bool.eq_false_iff.mpr hlast
        simp only [hlf, Bool.false_eq_true, ↓reduceIte, add_zero, Fin.val_last]
        exact Nat.testBit_lt_two_pow hlo_lt

private lemma bitsToNat_injective {m : ℕ} {a b : Fin m → Bool}
    (h : bitsToNat a = bitsToNat b) : a = b := by
  funext i
  rw [← bitsToNat_testBit a i, ← bitsToNat_testBit b i, h]

private lemma bitsToNat_natToBits {m n : ℕ} (hn : n < 2 ^ m) :
    bitsToNat (fun i : Fin m => Nat.testBit n i.1) = n := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < m
  · exact bitsToNat_testBit (fun i : Fin m => Nat.testBit n i.1) ⟨k, hk⟩
  · have h1 : bitsToNat (fun i : Fin m => Nat.testBit n i.1) < 2 ^ k :=
      lt_of_lt_of_le (bitsToNat_lt _) (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : n < 2 ^ k :=
      lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private lemma bitsToNat_zero {m : ℕ} : bitsToNat (fun _ : Fin m => false) = 0 := by
  simp [bitsToNat]

private lemma bitsToNat_eq_zero_iff {m : ℕ} (a : Fin m → Bool) :
    bitsToNat a = 0 ↔ ∀ i : Fin m, a i = false := by
  constructor
  · intro h i
    have := bitsToNat_injective (h.trans bitsToNat_zero.symm)
    exact congrFun this i
  · intro h
    have : a = fun _ => false := funext h
    rw [this, bitsToNat_zero]

private lemma bitsToNat_single_bit0 {m : ℕ} (hm : 0 < m) (b : Bool) :
    bitsToNat (fun i : Fin m => if i.1 = 0 then b else false) = if b then 1 else 0 := by
  unfold bitsToNat
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hne
    have h0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Section 2: Trivalent primitive modules -/

/-- Check `cond = true → a = b` on `B`-bit vectors (`1 + 2 * B` ports). -/
private lemma condEqVecNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (1 + 2 * B),
      N.isTrivalent ∧
      (∀ x : Fin (1 + 2 * B) → Bool,
        N.eval x =
          if x ⟨0, by omega⟩ = true →
              ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
          then 1 else 0) ∧
      N.size ≤ 15 * (B + 1) := by
  let net : Fin B → TensorNet K 3 := fun _ =>
    singleVertNet 3 (fun a => if a 0 = true → a 1 = a 2 then 1 else 0)
  let wire : ∀ i : Fin B, Fin 3 → Empty ⊕ Fin (1 + 2 * B) := fun i q =>
    if q.1 = 0 then Sum.inr ⟨0, by omega⟩
    else if q.1 = 1 then Sum.inr ⟨1 + i.1, by omega⟩
    else Sum.inr ⟨1 + B + i.1, by omega⟩
  obtain ⟨N, hT, hE, hS⟩ :=
    compileTrivModNet Empty (Fin B) (fun _ => 3) net
      (fun _ => singleVertNet_isTrivalent (by omega) _) wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x
    rw [hE x, Fintype.sum_unique]
    have hf : ∀ (a : Empty → Bool) (i : Fin B),
        (net i).eval (fun p => Sum.elim a x (wire i p)) =
        if x ⟨0, by omega⟩ = true →
            x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩ then 1 else 0 := fun _ _ =>
      singleVertNet_eval 3 _ _
    simp_rw [hf]
    by_cases h : x ⟨0, by omega⟩ = true →
        ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (fun hc => h hc i)
    · rw [if_neg h]
      have hex : ∃ i : Fin B, ¬ (x ⟨0, by omega⟩ = true →
          x ⟨1 + i.1, by omega⟩ = x ⟨1 + B + i.1, by omega⟩) := by
        by_contra hno; apply h; intro hc i
        by_contra hne; exact hno ⟨i, fun h' => hne (h' hc)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · refine le_trans hS ?_
    have hsz : ∀ i : Fin B, 3 * (net i).size = 12 := fun _ => by
      dsimp only [net]; rw [singleVertNet_size]
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fintype.card_empty]
    omega

/-- Check `cond = false → ∀ i, a i = false` on `B`-bit vectors (`1 + B` ports). -/
private lemma condZeroPinNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (1 + B),
      N.isTrivalent ∧
      (∀ x : Fin (1 + B) → Bool,
        N.eval x =
          if x ⟨0, by omega⟩ = false → ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = false
          then 1 else 0) ∧
      N.size ≤ 12 * (B + 1) := by
  let net : Fin B → TensorNet K 2 := fun _ =>
    singleVertNet 2 (fun a => if a 0 = false → a 1 = false then 1 else 0)
  let wire : ∀ i : Fin B, Fin 2 → Empty ⊕ Fin (1 + B) := fun i q =>
    if q.1 = 0 then Sum.inr ⟨0, by omega⟩ else Sum.inr ⟨1 + i.1, by omega⟩
  obtain ⟨N, hT, hE, hS⟩ :=
    compileTrivModNet Empty (Fin B) (fun _ => 2) net
      (fun _ => singleVertNet_isTrivalent (by omega) _) wire
  refine ⟨N, hT, ?_, ?_⟩
  · intro x
    rw [hE x, Fintype.sum_unique]
    have hf : ∀ (a : Empty → Bool) (i : Fin B),
        (net i).eval (fun p => Sum.elim a x (wire i p)) =
        if x ⟨0, by omega⟩ = false → x ⟨1 + i.1, by omega⟩ = false then 1 else 0 := fun _ _ =>
      singleVertNet_eval 2 _ _
    simp_rw [hf]
    by_cases h : x ⟨0, by omega⟩ = false → ∀ i : Fin B, x ⟨1 + i.1, by omega⟩ = false
    · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (fun hc => h hc i)
    · rw [if_neg h]
      have hex : ∃ i : Fin B, ¬ (x ⟨0, by omega⟩ = false → x ⟨1 + i.1, by omega⟩ = false) := by
        by_contra hno; apply h; intro hc i
        by_contra hne; exact hno ⟨i, fun h' => hne (h' hc)⟩
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · refine le_trans hS ?_
    have hsz : ∀ i : Fin B, 3 * (net i).size = 9 := fun _ => by
      dsimp only [net]; rw [singleVertNet_size]
    simp_rw [hsz]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fintype.card_empty]
    omega

/-- Check `out = decide (∀ i, a i = false)` on `B`-bit vectors (`B + 1` ports). -/
private lemma eqZeroBitNet_exists {K : Type} [Field K] (B : ℕ) :
    ∃ N : TensorNet K (B + 1),
      N.isTrivalent ∧
      (∀ x : Fin (B + 1) → Bool,
        N.eval x =
          if x ⟨B, by omega⟩ = decide (∀ i : Fin B, x ⟨i.1, by omega⟩ = false)
          then 1 else 0) ∧
      N.size ≤ 18 * (B + 1) := by
  let Mod := Unit ⊕ Fin B ⊕ Unit
  let arity : Mod → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 3) (fun _ => 2))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | Sum.inr (Sum.inl _) => singleVertNet 3 (fun a => if a 2 = (a 0 && !a 1) then 1 else 0)
    | Sum.inr (Sum.inr ()) => singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → Fin (B + 1) ⊕ Fin (B + 1) := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl ⟨0, by omega⟩
    | Sum.inr (Sum.inl i) => fun q =>
        if q.1 = 0 then Sum.inl ⟨i.1, by omega⟩
        else if q.1 = 1 then Sum.inr ⟨i.1, by omega⟩
        else Sum.inl ⟨i.1 + 1, by omega⟩
    | Sum.inr (Sum.inr ()) => fun q =>
        if q.1 = 0 then Sum.inl ⟨B, by omega⟩ else Sum.inr ⟨B, by omega⟩
  have hT : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | i | ⟨⟩
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
  obtain ⟨N, hNt, hNe, hNs⟩ := compileTrivModNet (Fin (B + 1)) Mod arity net hT wire
  refine ⟨N, hNt, ?_, ?_⟩
  · intro x
    rw [hNe x]
    let good : Fin (B + 1) → Bool :=
      fun k => decide (∀ i : Fin B, i.1 < k.1 → x ⟨i.1, by omega⟩ = false)
    have hterm : ∀ assign : Fin (B + 1) → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then
          (if x ⟨B, by omega⟩ = decide (∀ i : Fin B, x ⟨i.1, by omega⟩ = false) then 1 else 0)
        else 0 := by
      intro assign
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [Fintype.prod_unique]
      have h0 : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
          if assign ⟨0, by omega⟩ = true then 1 else 0 := singleVertNet_eval 1 _ _
      have hend : (net (Sum.inr (Sum.inr ()))).eval
          (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr ())) p)) =
          if assign ⟨B, by omega⟩ = x ⟨B, by omega⟩ then 1 else 0 := singleVertNet_eval 2 _ _
      have hstep : (∏ i : Fin B, (net (Sum.inr (Sum.inl i))).eval
            (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl i)) p))) =
          if ∀ i : Fin B, assign ⟨i.1 + 1, by omega⟩ = (assign ⟨i.1, by omega⟩ && !x ⟨i.1, by omega⟩)
          then 1 else 0 := by
        have hf : ∀ i : Fin B,
            (net (Sum.inr (Sum.inl i))).eval
              (fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl i)) p)) =
            if assign ⟨i.1 + 1, by omega⟩ = (assign ⟨i.1, by omega⟩ && !x ⟨i.1, by omega⟩)
            then 1 else 0 := fun i => singleVertNet_eval 3 _ _
        simp_rw [hf]
        by_cases h : ∀ i : Fin B, assign ⟨i.1 + 1, by omega⟩ = (assign ⟨i.1, by omega⟩ && !x ⟨i.1, by omega⟩)
        · rw [if_pos h]; exact Finset.prod_eq_one fun i _ => if_pos (h i)
        · rw [if_neg h]
          obtain ⟨i, hi⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
      rw [h0, hstep, hend]
      by_cases hg : assign = good
      · rw [if_pos hg]; subst hg
        have hr0 : good ⟨0, by omega⟩ = true := by simp [good]
        have hrs : ∀ i : Fin B, good ⟨i.1 + 1, by omega⟩ = (good ⟨i.1, by omega⟩ && !x ⟨i.1, by omega⟩) := by
          intro i
          dsimp only [good]
          rw [Bool.eq_iff_iff]
          simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
          constructor
          · intro h; refine ⟨fun j hj => h j (by omega), h i (by omega)⟩
          · rintro ⟨h1, h2⟩ j hj
            by_cases hlt : j.1 < i.1
            · exact h1 j hlt
            · have : j = i := Fin.ext (by omega)
              subst this; exact h2
        rw [if_pos hr0, if_pos hrs, one_mul, one_mul]
        have hgb : good ⟨B, by omega⟩ = decide (∀ i : Fin B, x ⟨i.1, by omega⟩ = false) := by
          dsimp only [good]; rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
          exact ⟨fun h i => h i i.2, fun h i _ => h i⟩
        rw [hgb]
        by_cases he : decide (∀ i : Fin B, x ⟨i.1, by omega⟩ = false) = x ⟨B, by omega⟩
        · rw [if_pos he, if_pos he.symm]
        · rw [if_neg he, if_neg (Ne.symm he)]
      · rw [if_neg hg]
        by_cases hr0 : assign ⟨0, by omega⟩ = true
        · by_cases hrs : ∀ i : Fin B, assign ⟨i.1 + 1, by omega⟩ = (assign ⟨i.1, by omega⟩ && !x ⟨i.1, by omega⟩)
          · exfalso; apply hg; funext ⟨k, hk⟩
            induction k with
            | zero => simpa [good] using hr0
            | succ m ih =>
              rw [hrs ⟨m, by omega⟩, ih (by omega)]
              dsimp only [good]; rw [Bool.eq_iff_iff]
              simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
              constructor
              · rintro ⟨h1, h2⟩ j hj
                by_cases hlt : j.1 < m
                · exact h1 j hlt
                · have hjm : j = ⟨m, by omega⟩ := Fin.ext (by show j.1 = m; omega)
                  rw [hjm]; exact h2
              · intro h
                exact ⟨fun j hj => h j (by omega), h ⟨m, by omega⟩ (by show m < m + 1; omega)⟩
          · rw [if_neg hrs, zero_mul, mul_zero]
        · rw [if_neg hr0, zero_mul]
    simp_rw [hterm]
    exact sum_ite_eq_val good
      (if x ⟨B, by omega⟩ = decide (∀ i : Fin B, x ⟨i.1, by omega⟩ = false) then 1 else 0)
  · refine le_trans hNs ?_
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have h1 : 3 * (net (Sum.inl default)).size = 6 := rfl
    have h2 : ∀ i : Fin B, 3 * (net (Sum.inr (Sum.inl i))).size = 12 := fun _ => rfl
    have h3 : 3 * (net (Sum.inr (Sum.inr default))).size = 9 := rfl
    rw [h1, h3]; simp_rw [h2]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega

/-! ## Section 3: Part 1 (`sortFun` base-change and `permRouteFun`) -/

private lemma sortFun_baseChange {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (h lkey v : ℕ) :
    netVol K (sortFun K h lkey v) ≤ netVol k (sortFun k h lkey v) := by
  refine netVol_baseChange ι (sortFun k h lkey v) (sortFun K h lkey v) fun x => ?_
  unfold sortFun; dsimp only
  split_ifs <;> simp

private lemma tagFun_baseChange {k K : Type} [Field k] [Field K] (ι : k →+* K)
    (h w : ℕ) :
    netVol K (tagFun K h w) ≤ netVol k (tagFun k h w) := by
  refine netVol_baseChange ι (tagFun k h w) (tagFun K h w) fun x => ?_
  unfold tagFun; dsimp only
  split_ifs <;> simp

private lemma permRouteFun_bound {K : Type} [Field K] (C_1 κ : ℝ) (hC1 : 0 < C_1) (hκ : 0 < κ)
    (hTag : ∀ h : ℕ, 1 ≤ h → (netVol K (tagFun K h h) : ℝ) ≤ C_1 * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))
    (h W_pay : ℕ) (hh : 1 ≤ h) (hW : 1 ≤ W_pay) :
    let permRouteFun : (Fin (2 ^ h * (h + 2 * W_pay)) → Bool) → K := fun input =>
      let tag (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
        ⟨bitsToNat (fun b : Fin h => input (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
          bitsToNat_lt _⟩
      let srcPay (i : Fin (2 ^ h)) (b : Fin W_pay) : Bool :=
        input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))
      let dstPay (j : Fin (2 ^ h)) (b : Fin W_pay) : Bool :=
        input (finProdFinEquiv (j, ⟨h + W_pay + b.1, by omega⟩))
      if Function.Bijective tag ∧ ∀ i : Fin (2 ^ h), dstPay (tag i) = srcPay i then 1 else 0
    (netVol K permRouteFun : ℝ) ≤
      (3 * C_1 + 10) * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) * (h : ℝ) ^ κ := by
  intro permRouteFun
  let K_sl : ℕ := (W_pay + h - 1) / h
  have hK_pos : 1 ≤ K_sl := Nat.div_pos (by omega) (by omega)
  have hW_le : W_pay ≤ K_sl * h := by
    dsimp only [K_sl]
    have hdiv := Nat.div_add_mod (W_pay + h - 1) h
    have hmod : (W_pay + h - 1) % h < h := Nat.mod_lt _ (by omega)
    rw [Nat.mul_comm]; omega
  have hKh_le : K_sl * h ≤ W_pay + h := by
    dsimp only [K_sl]
    have := Nat.div_mul_le_self (W_pay + h - 1) h
    omega
  obtain ⟨N_tag, hNt, hNe, hNsz⟩ := netVol_exists_optimal (tagFun K h h)
  let Mod := Unit ⊕ Fin K_sl
  let arity : Mod → ℕ := Sum.elim (fun _ => 1) (fun _ => 2 ^ h * (h + 2 * h))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr _ => N_tag
  let wire : ∀ m : Mod, Fin (arity m) → Unit ⊕ Fin (2 ^ h * (h + 2 * W_pay)) := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl ()
    | Sum.inr s => fun p =>
        let pr := finProdFinEquiv.symm p
        let i : Fin (2 ^ h) := pr.1
        let k : ℕ := pr.2.1
        if hk1 : k < h then
          Sum.inr (finProdFinEquiv (i, ⟨k, by omega⟩))
        else if hk2 : k < h + h then
          let idx := s.1 * h + (k - h)
          if hi : idx < W_pay then Sum.inr (finProdFinEquiv (i, ⟨h + idx, by omega⟩))
          else Sum.inl ()
        else
          let idx := s.1 * h + (k - (h + h))
          if hi : idx < W_pay then Sum.inr (finProdFinEquiv (i, ⟨h + W_pay + idx, by omega⟩))
          else Sum.inl ()
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | s
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · exact hNt
  obtain ⟨N, hNtriv, hNeval, hNsize⟩ := compileTrivModNet Unit Mod arity net hTriv wire
  have hEq : N.eval = permRouteFun := by
    funext x
    rw [hNeval x]
    let zAssign : Unit → Bool := fun _ => false
    let tagX (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
      ⟨bitsToNat (fun b : Fin h => x (finProdFinEquiv (i, ⟨b.1, by omega⟩))), bitsToNat_lt _⟩
    have hterm : ∀ assign : Unit → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = zAssign then permRouteFun x else 0 := by
      intro assign
      rw [Fintype.prod_sum_type, Fintype.prod_unique]
      have h0 : (net (Sum.inl ())).eval (fun p => Sum.elim assign x (wire (Sum.inl ()) p)) =
          if assign () = false then 1 else 0 := singleVertNet_eval 1 _ _
      rw [h0]
      by_cases ha : assign = zAssign
      · rw [if_pos ha]; subst ha
        rw [if_pos rfl, one_mul]
        have hs : ∀ s : Fin K_sl,
            (net (Sum.inr s)).eval (fun p => Sum.elim zAssign x (wire (Sum.inr s) p)) =
            if Function.Bijective tagX ∧
               ∀ (i : Fin (2 ^ h)) (b : Fin h) (hi : s.1 * h + b.1 < W_pay),
                 x (finProdFinEquiv (tagX i, ⟨h + W_pay + (s.1 * h + b.1), by omega⟩)) =
                 x (finProdFinEquiv (i, ⟨h + (s.1 * h + b.1), by omega⟩))
            then 1 else 0 := by
          intro s
          change N_tag.eval _ = _
          rw [hNe]
          unfold tagFun; dsimp only
          have htag_eq : ∀ i : Fin (2 ^ h),
              (⟨bitsToNat (fun b : Fin h => Sum.elim zAssign x
                  (wire (Sum.inr s) (finProdFinEquiv (i, ⟨b.1, by omega⟩)))),
                bitsToNat_lt _⟩ : Fin (2 ^ h)) = tagX i := by
            intro i; dsimp only [tagX]; refine Fin.ext ?_; dsimp only; congr 1; funext b
            dsimp only [wire]
            simp only [Equiv.symm_apply_apply]
            simp [b.2]
          have hiff :
              (Function.Bijective (fun i : Fin (2 ^ h) =>
                  (⟨bitsToNat (fun b : Fin h => Sum.elim zAssign x
                      (wire (Sum.inr s) (finProdFinEquiv (i, ⟨b.1, by omega⟩)))),
                    bitsToNat_lt _⟩ : Fin (2 ^ h))) ∧
                ∀ i : Fin (2 ^ h),
                  (fun b : Fin h => Sum.elim zAssign x
                    (wire (Sum.inr s) (finProdFinEquiv (
                      ⟨bitsToNat (fun c : Fin h => Sum.elim zAssign x
                        (wire (Sum.inr s) (finProdFinEquiv (i, ⟨c.1, by omega⟩)))),
                        bitsToNat_lt _⟩,
                      ⟨h + h + b.1, by omega⟩)))) =
                  (fun b : Fin h => Sum.elim zAssign x
                    (wire (Sum.inr s) (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))))) ↔
              (Function.Bijective tagX ∧
               ∀ (i : Fin (2 ^ h)) (b : Fin h) (hi : s.1 * h + b.1 < W_pay),
                 x (finProdFinEquiv (tagX i, ⟨h + W_pay + (s.1 * h + b.1), by omega⟩)) =
                 x (finProdFinEquiv (i, ⟨h + (s.1 * h + b.1), by omega⟩))) := by
            have hfun_eq :
                (fun i : Fin (2 ^ h) =>
                  (⟨bitsToNat (fun b : Fin h => Sum.elim zAssign x
                      (wire (Sum.inr s) (finProdFinEquiv (i, ⟨b.1, by omega⟩)))),
                    bitsToNat_lt _⟩ : Fin (2 ^ h))) = tagX := funext htag_eq
            have hbody_iff :
                (∀ i : Fin (2 ^ h),
                  (fun b : Fin h => Sum.elim zAssign x
                    (wire (Sum.inr s) (finProdFinEquiv (
                      ⟨bitsToNat (fun c : Fin h => Sum.elim zAssign x
                        (wire (Sum.inr s) (finProdFinEquiv (i, ⟨c.1, by omega⟩)))),
                        bitsToNat_lt _⟩,
                      ⟨h + h + b.1, by omega⟩)))) =
                  (fun b : Fin h => Sum.elim zAssign x
                    (wire (Sum.inr s) (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))))) ↔
                (∀ (i : Fin (2 ^ h)) (b : Fin h) (hi : s.1 * h + b.1 < W_pay),
                  x (finProdFinEquiv (tagX i, ⟨h + W_pay + (s.1 * h + b.1), by omega⟩)) =
                  x (finProdFinEquiv (i, ⟨h + (s.1 * h + b.1), by omega⟩))) := by
              constructor
              · intro hall i b hi
                have hb := congrFun (hall i) b
                rw [htag_eq i] at hb
                dsimp only [wire] at hb
                simp only [Equiv.symm_apply_apply] at hb
                have hnot1 : ¬ (h + h + b.1 < h) := by omega
                have hnot2 : ¬ (h + h + b.1 < h + h) := by omega
                have hnot3 : ¬ (h + b.1 < h) := by omega
                have hlt3 : h + b.1 < h + h := by omega
                have hsub1 : h + h + b.1 - (h + h) = b.1 := by omega
                have hsub2 : h + b.1 - h = b.1 := by omega
                simp only [hnot1, hnot2, hnot3, hlt3, hsub1, hsub2, ↓reduceDIte, hi, Sum.elim_inr] at hb
                exact hb
              · intro hall i; funext b
                rw [htag_eq i]
                dsimp only [wire]
                simp only [Equiv.symm_apply_apply]
                have hnot1 : ¬ (h + h + b.1 < h) := by omega
                have hnot2 : ¬ (h + h + b.1 < h + h) := by omega
                have hnot3 : ¬ (h + b.1 < h) := by omega
                have hlt3 : h + b.1 < h + h := by omega
                have hsub1 : h + h + b.1 - (h + h) = b.1 := by omega
                have hsub2 : h + b.1 - h = b.1 := by omega
                simp only [hnot1, hnot2, hnot3, hlt3, hsub1, hsub2, ↓reduceDIte]
                by_cases hi : s.1 * h + b.1 < W_pay
                · simp only [hi, ↓reduceDIte, Sum.elim_inr]
                  exact hall i b hi
                · simp [hi, zAssign]
            exact and_congr (by rw [hfun_eq]) hbody_iff
          by_cases hP :
              Function.Bijective tagX ∧
              ∀ (i : Fin (2 ^ h)) (b : Fin h) (hi : s.1 * h + b.1 < W_pay),
                x (finProdFinEquiv (tagX i, ⟨h + W_pay + (s.1 * h + b.1), by omega⟩)) =
                x (finProdFinEquiv (i, ⟨h + (s.1 * h + b.1), by omega⟩))
          · rw [if_pos (hiff.mpr hP), if_pos hP]
          · rw [if_neg (mt hiff.mp hP), if_neg hP]
        simp_rw [hs]
        dsimp only [permRouteFun]
        by_cases hall :
            Function.Bijective tagX ∧
            ∀ i : Fin (2 ^ h),
              (fun b : Fin W_pay => x (finProdFinEquiv (tagX i, ⟨h + W_pay + b.1, by omega⟩))) =
              (fun b : Fin W_pay => x (finProdFinEquiv (i, ⟨h + b.1, by omega⟩)))
        · rw [if_pos hall]
          refine Finset.prod_eq_one fun s _ => if_pos ⟨hall.1, fun i b hi => ?_⟩
          exact congrFun (hall.2 i) ⟨s.1 * h + b.1, hi⟩
        · rw [if_neg hall]
          by_cases hbij : Function.Bijective tagX
          · have hnot : ∃ i : Fin (2 ^ h), ∃ b : Fin W_pay,
                x (finProdFinEquiv (tagX i, ⟨h + W_pay + b.1, by omega⟩)) ≠
                x (finProdFinEquiv (i, ⟨h + b.1, by omega⟩)) := by
              by_contra hno; apply hall; refine ⟨hbij, fun i => funext fun b => ?_⟩
              by_contra hne; exact hno ⟨i, b, hne⟩
            obtain ⟨i, b, hb⟩ := hnot
            let s : Fin K_sl := ⟨b.1 / h, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩
            let r : Fin h := ⟨b.1 % h, Nat.mod_lt _ (by omega)⟩
            have hsr : s.1 * h + r.1 = b.1 := by
              dsimp only [s, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod b.1 h
            refine Finset.prod_eq_zero (Finset.mem_univ s) (if_neg ?_)
            rintro ⟨_, h2⟩
            have hEqb := h2 i r (by omega)
            simp only [hsr] at hEqb
            exact hb hEqb
          · refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hK_pos⟩ : Fin K_sl)) (if_neg ?_)
            exact fun h => hbij h.1
      · rw [if_neg ha]
        have haf : assign () ≠ false := fun h => ha (funext fun u => by cases u; exact h)
        rw [if_neg haf, zero_mul]
    simp_rw [hterm]
    exact sum_ite_eq_val zAssign (permRouteFun x)
  have hle_nat : netVol K permRouteFun ≤
      3 * K_sl * netVol K (tagFun K h h) + 2 ^ h * (h + 2 * W_pay) + 7 := by
    calc netVol K permRouteFun ≤ N.size := netVol_le_of_exists N hNtriv hEq
      _ ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card Unit + 2 ^ h * (h + 2 * W_pay) := hNsize
      _ = 3 * (net (Sum.inl ())).size + (∑ _s : Fin K_sl, 3 * N_tag.size) + 1 +
          2 ^ h * (h + 2 * W_pay) := by
          rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.card_unit]; rfl
      _ = 6 + K_sl * (3 * netVol K (tagFun K h h)) + 1 + 2 ^ h * (h + 2 * W_pay) := by
          have h0 : 3 * (net (Sum.inl ())).size = 6 := rfl
          rw [h0, hNsz]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 3 * K_sl * netVol K (tagFun K h h) + 2 ^ h * (h + 2 * W_pay) + 7 := by ring
  have hreal_le : (netVol K permRouteFun : ℝ) ≤
      3 * (K_sl : ℝ) * (netVol K (tagFun K h h) : ℝ) +
      ((2 ^ h * (h + 2 * W_pay) + 7 : ℕ) : ℝ) := by
    have hcast : ((3 * K_sl * netVol K (tagFun K h h) + (2 ^ h * (h + 2 * W_pay) + 7) : ℕ) : ℝ) =
        3 * (K_sl : ℝ) * (netVol K (tagFun K h h) : ℝ) +
        ((2 ^ h * (h + 2 * W_pay) + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [← hcast]
    exact_mod_cast (by omega : netVol K permRouteFun ≤
      3 * K_sl * netVol K (tagFun K h h) + (2 ^ h * (h + 2 * W_pay) + 7))
  have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have h1_le_hκ : (1 : ℝ) ≤ (h : ℝ) ^ κ := Real.one_le_rpow h1_le_h (le_of_lt hκ)
  have hpow_split : (h : ℝ) ^ (1 + κ) = (h : ℝ) * (h : ℝ) ^ κ := by
    rw [Real.rpow_add hh_pos, Real.rpow_one]
  have hterm1 : 3 * (K_sl : ℝ) * (netVol K (tagFun K h h) : ℝ) ≤
      3 * C_1 * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) * (h : ℝ) ^ κ := by
    have hK_le : (K_sl : ℝ) * (h : ℝ) ≤ ((W_pay + h : ℕ) : ℝ) := by exact_mod_cast hKh_le
    calc 3 * (K_sl : ℝ) * (netVol K (tagFun K h h) : ℝ)
        ≤ 3 * (K_sl : ℝ) * (C_1 * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) := by
          gcongr; exact hTag h hh
      _ = 3 * C_1 * (2 ^ h : ℝ) * ((K_sl : ℝ) * (h : ℝ)) * (h : ℝ) ^ κ := by
          rw [hpow_split]; ring
      _ ≤ 3 * C_1 * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) * (h : ℝ) ^ κ := by
          have h2p : (0 : ℝ) ≤ (2 ^ h : ℝ) := by positivity
          have hκp : (0 : ℝ) ≤ (h : ℝ) ^ κ := by positivity
          have h1 : 3 * C_1 * (2 ^ h : ℝ) * ((K_sl : ℝ) * (h : ℝ)) ≤
              3 * C_1 * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) := by
            have : (0 : ℝ) ≤ 3 * C_1 * (2 ^ h : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left hK_le this
          exact mul_le_mul_of_nonneg_right h1 hκp
  have hterm2 : ((2 ^ h * (h + 2 * W_pay) + 7 : ℕ) : ℝ) ≤
      10 * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) * (h : ℝ) ^ κ := by
    have h2p : 2 ≤ 2 ^ h := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    have hWh : 2 ≤ W_pay + h := by omega
    have hnat : 2 ^ h * (h + 2 * W_pay) + 7 ≤ 10 * 2 ^ h * (W_pay + h) := by nlinarith
    have hR : ((2 ^ h * (h + 2 * W_pay) + 7 : ℕ) : ℝ) ≤
        10 * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) := by exact_mod_cast hnat
    have hnn : (0 : ℝ) ≤ 10 * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) := by positivity
    nlinarith
  linarith

/-! ## Section 4: Part 2 (`matchPairsFun` via `sortFun`) -/

/-- Uniqueness of the stable sorting permutation on `Fin n`. -/
private lemma stable_sort_perm_unique {n : ℕ} (key : Fin n → ℕ)
    (π₁ π₂ : Fin n ≃ Fin n)
    (h1 : ∀ i j : Fin n, i < j → key (π₁ i) < key (π₁ j) ∨ (key (π₁ i) = key (π₁ j) ∧ π₁ i < π₁ j))
    (h2 : ∀ i j : Fin n, i < j → key (π₂ i) < key (π₂ j) ∨ (key (π₂ i) = key (π₂ j) ∧ π₂ i < π₂ j)) :
    π₁ = π₂ := by
  let ltKey : Fin n → Fin n → Prop := fun a b => key a < key b ∨ (key a = key b ∧ a < b)
  have hlt_asym : ∀ a b, ltKey a b → ¬ ltKey b a := by
    intro a b hab hba
    rcases hab with h | ⟨he, hl⟩ <;> rcases hba with h' | ⟨_, hl'⟩
    · omega
    · omega
    · omega
    · exact lt_asymm hl hl'
  have hlt_iff : ∀ (π : Fin n ≃ Fin n),
      (∀ i j : Fin n, i < j → ltKey (π i) (π j)) →
      ∀ i j : Fin n, i < j ↔ ltKey (π i) (π j) := by
    intro π hπ i j
    refine ⟨hπ i j, fun hlt => ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · subst h; exact absurd hlt (by rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h)
    · exact absurd (hπ j i h) (hlt_asym _ _ hlt)
  have hcnt : ∀ (π : Fin n ≃ Fin n) (hπ : ∀ i j : Fin n, i < j → ltKey (π i) (π j)) (i : Fin n),
      i.1 = (Finset.univ.filter fun b : Fin n => ltKey b (π i)).card := by
    intro π hπ i
    have heq : (Finset.univ.filter fun b : Fin n => ltKey b (π i)).card =
        (Finset.univ.filter fun j : Fin n => j < i).card := by
      refine Finset.card_bij (fun b _ => π.symm b) ?_ (fun _ _ _ _ h => π.symm.injective h) ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        rw [hlt_iff π hπ, π.apply_symm_apply]
        exact hb
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact ⟨π j, (hlt_iff π hπ j i).mp hj, π.symm_apply_apply j⟩
    rw [heq]
    have hfin : (Finset.univ.filter fun j : Fin n => j < i).card = i.1 := by
      have hsub : Finset.univ.filter (fun j : Fin n => j < i) =
          Finset.attachFin (Finset.range i.1) (fun m hm => lt_trans (Finset.mem_range.mp hm) i.2) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
          Finset.mem_range]; rfl
      rw [hsub, Finset.card_attachFin, Finset.card_range]
    exact hfin.symm
  ext i
  have hbi : π₁.symm (π₂ i) = i := by
    refine Fin.ext ?_
    have hA := hcnt π₁ h1 (π₁.symm (π₂ i))
    have hB := hcnt π₂ h2 i
    rw [π₁.apply_symm_apply] at hA
    omega
  have := congrArg π₁ hbi
  rw [π₁.apply_symm_apply] at this
  exact congrArg Fin.val this.symm

/-- Existence of the unique stable sorting permutation on `Fin n` via injective key `key i * n + i`. -/
private lemma stable_sort_perm_exists {n : ℕ} (key : Fin n → ℕ) :
    ∃ π : Fin n ≃ Fin n,
      ∀ i j : Fin n, i < j →
        key (π i) < key (π j) ∨ (key (π i) = key (π j) ∧ π i < π j) := by
  let code (a : Fin n) : ℕ := key a * n + a.1
  have hcode_inj : Function.Injective code := by
    intro a b hab
    have hdiv := congrArg (· / n) hab
    have hmod := congrArg (· % n) hab
    by_cases hn : n = 0
    · subst hn; exact Fin.elim0 a
    · have hnp : 0 < n := Nat.pos_of_ne_zero hn
      have ha : code a % n = a.1 := by
        dsimp only [code]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
      have hb : code b % n = b.1 := by
        dsimp only [code]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      rw [ha, hb] at hmod; exact Fin.ext hmod
  let S : Finset ℕ := Finset.univ.image code
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injective _ hcode_inj, Finset.card_univ, Fintype.card_fin]
  let emb : Fin n ↪o ℕ := S.orderEmbOfFin hScard
  have hmem : ∀ i : Fin n, ∃ a : Fin n, code a = emb i := fun i =>
    Finset.mem_image.mp (Finset.orderEmbOfFin_mem S hScard i) |> fun ⟨a, _, ha⟩ => ⟨a, ha⟩
  let f : Fin n → Fin n := fun i => (hmem i).choose
  have hf_code : ∀ i : Fin n, code (f i) = emb i := fun i => (hmem i).choose_spec
  have hf_inj : Function.Injective f := fun i j hij =>
    emb.injective (by rw [← hf_code i, ← hf_code j, hij])
  let π : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨π, fun i j hij => ?_⟩
  have hlt : code (π i) < code (π j) := by
    change code (f i) < code (f j)
    rw [hf_code i, hf_code j]
    exact emb.strictMono hij
  dsimp only [code] at hlt
  rcases lt_trichotomy (key (π i)) (key (π j)) with h | he | hgt
  · exact Or.inl h
  · rw [he] at hlt; exact Or.inr ⟨he, by simp only [Fin.lt_def]; omega⟩
  · have h1 : key (π j) * n + n ≤ key (π i) * n := by
      have : (key (π j) + 1) * n ≤ key (π i) * n := Nat.mul_le_mul_right n (by omega)
      rw [Nat.add_mul, one_mul] at this; exact this
    have hjlt := (π j).2
    omega

/-- Numeric value of the composite `(inactive, key, side)` sort key. -/
private lemma bitsToNat_sortKey {lkey : ℕ} (inact side : Bool) (key : Fin lkey → Bool) :
    bitsToNat (fun b : Fin (lkey + 2) =>
      if hb0 : b.1 = 0 then side
      else if hb : b.1 ≤ lkey then key ⟨b.1 - 1, by omega⟩
      else inact) =
    (if inact then 2 ^ (lkey + 1) else 0) + 2 * bitsToNat key + (if side then 1 else 0) := by
  let vec : Fin (lkey + 2) → Bool := fun b =>
    if hb0 : b.1 = 0 then side
    else if hb : b.1 ≤ lkey then key ⟨b.1 - 1, by omega⟩
    else inact
  unfold bitsToNat
  rw [Fin.sum_univ_castSucc]
  have hlast : (if vec (Fin.last (lkey + 1)) then 2 ^ (Fin.last (lkey + 1) : Fin (lkey + 2)).1 else 0) =
      if inact then 2 ^ (lkey + 1) else 0 := by
    dsimp only [vec]; simp [Fin.val_last]
  rw [hlast]
  rw [Fin.sum_univ_succ]
  have h0 : (if vec (Fin.castSucc (0 : Fin (lkey + 1))) then
      2 ^ ((Fin.castSucc (0 : Fin (lkey + 1))) : Fin (lkey + 2)).1 else 0) =
      if side then 1 else 0 := by
    dsimp only [vec]; simp
  rw [h0]
  have hmid : (∑ i : Fin lkey,
      if vec (Fin.castSucc i.succ) then 2 ^ ((Fin.castSucc i.succ : Fin (lkey + 2)).1) else 0) =
      2 * ∑ i : Fin lkey, if key i then 2 ^ i.1 else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [vec]
    have h1 : (Fin.castSucc i.succ : Fin (lkey + 2)).1 = i.1 + 1 := rfl
    have hne0 : ¬ (i.1 + 1 = 0) := by omega
    have hle : i.1 + 1 ≤ lkey := by omega
    simp only [h1, hne0, ↓reduceDIte, hle, Nat.add_sub_cancel]
    split_ifs <;> simp [pow_succ, Nat.mul_comm]
  rw [hmid]; omega

private inductive MatchVar (N_A N_B h totW half : ℕ) : Type
  | vFalse
  | vTrue
  | vInA (i : Fin N_A)
  | vInB (j : Fin N_B)
  | vOut (r : Fin (2 ^ h)) (b : Fin totW)
  | vActE (k : Fin half)
  | vLeN (k : Fin half)
  deriving DecidableEq

private def matchVarEquiv (N_A N_B h totW half : ℕ) :
    MatchVar N_A N_B h totW half ≃
      Unit ⊕ Unit ⊕ Fin N_A ⊕ Fin N_B ⊕ (Fin (2 ^ h) × Fin totW) ⊕ Fin half ⊕ Fin half where
  toFun
    | .vFalse => Sum.inl ()
    | .vTrue => Sum.inr (Sum.inl ())
    | .vInA i => Sum.inr (Sum.inr (Sum.inl i))
    | .vInB j => Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))
    | .vOut r b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))))
    | .vActE k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    | .vLeN k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
  invFun
    | Sum.inl () => .vFalse
    | Sum.inr (Sum.inl ()) => .vTrue
    | Sum.inr (Sum.inr (Sum.inl i)) => .vInA i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl j))) => .vInB j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))) => .vOut r b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => .vActE k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))) => .vLeN k
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟩ | i | j | ⟨r, b⟩ | k | k <;> rfl

private instance instFintypeMatchVar (N_A N_B h totW half : ℕ) :
    Fintype (MatchVar N_A N_B h totW half) :=
  Fintype.ofEquiv _ (matchVarEquiv N_A N_B h totW half).symm

private inductive MatchMod (N_A N_B half : ℕ) : Type
  | mFalse
  | mTrue
  | mNotA (i : Fin N_A)
  | mNotB (j : Fin N_B)
  | mSort
  | mPairFlags (k : Fin half)
  | mPairSides (k : Fin half)
  | mPairEqK (k : Fin half)
  | mPairEqV (k : Fin half)
  | mLeNext (k : Fin half)
  | mNextChk (k : Fin half)
  deriving DecidableEq

private def matchModEquiv (N_A N_B half : ℕ) :
    MatchMod N_A N_B half ≃
      (Unit ⊕ Unit ⊕ Fin N_A ⊕ Fin N_B ⊕ Unit) ⊕
      (Fin half ⊕ Fin half ⊕ Fin half ⊕ Fin half ⊕ Fin half ⊕ Fin half) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mNotA i => Sum.inl (Sum.inr (Sum.inr (Sum.inl i)))
    | .mNotB j => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    | .mSort => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    | .mPairFlags k => Sum.inr (Sum.inl k)
    | .mPairSides k => Sum.inr (Sum.inr (Sum.inl k))
    | .mPairEqK k => Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))
    | .mPairEqV k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
    | .mLeNext k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    | .mNextChk k => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl i))) => .mNotA i
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) => .mNotB j
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => .mSort
    | Sum.inr (Sum.inl k) => .mPairFlags k
    | Sum.inr (Sum.inr (Sum.inl k)) => .mPairSides k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl k))) => .mPairEqK k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) => .mPairEqV k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))) => .mLeNext k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k))))) => .mNextChk k
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | i | j | ⟨⟩) | (k | k | k | k | k | k) <;> rfl

private instance instFintypeMatchMod (N_A N_B half : ℕ) :
    Fintype (MatchMod N_A N_B half) :=
  Fintype.ofEquiv _ (matchModEquiv N_A N_B half).symm

private def matchInRec {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (b : Fin (lkey + 2 + v)) : Bool :=
  if hA : i.1 < N_A then
    if hb0 : b.1 = 0 then false
    else if hb : b.1 ≤ lkey then keyAbits ⟨i.1, hA⟩ ⟨b.1 - 1, by omega⟩
    else if hbl : b.1 = lkey + 1 then !actA ⟨i.1, hA⟩
    else valA ⟨i.1, hA⟩ ⟨b.1 - (lkey + 2), by omega⟩
  else if hB : i.1 < N_A + N_B then
    let j : Fin N_B := ⟨i.1 - N_A, by omega⟩
    if hb0 : b.1 = 0 then true
    else if hb : b.1 ≤ lkey then keyBbits j ⟨b.1 - 1, by omega⟩
    else if hbl : b.1 = lkey + 1 then !actB j
    else valB j ⟨b.1 - (lkey + 2), by omega⟩
  else
    decide (b.1 = lkey + 1)

private def matchInSortKey {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) : ℕ :=
  bitsToNat fun b : Fin (lkey + 2) =>
    matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩

private lemma matchInSortKey_A {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (a : Fin N_A) (ha : i.1 = a.1) :
    matchInSortKey actA keyAbits valA actB keyBbits valB i =
      (if !actA a then 2 ^ (lkey + 1) else 0) + 2 * bitsToNat (keyAbits a) := by
  have hA : i.1 < N_A := ha ▸ a.2
  have hvec := bitsToNat_sortKey (!actA a) false (keyAbits a)
  unfold matchInSortKey
  have heq : (fun b : Fin (lkey + 2) =>
        matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩) =
      (fun b : Fin (lkey + 2) =>
        if hb0 : b.1 = 0 then false
        else if hb : b.1 ≤ lkey then keyAbits a ⟨b.1 - 1, by omega⟩
        else !actA a) := by
    funext b; unfold matchInRec; rw [dif_pos hA]
    have hbl : b.1 < lkey + 2 := b.2
    have hia : (⟨i.1, hA⟩ : Fin N_A) = a := Fin.ext ha
    by_cases h0 : b.1 = 0
    · simp [h0]
    · by_cases h1 : b.1 ≤ lkey
      · simp [h0, h1, hia]
      · have h2 : b.1 = lkey + 1 := by omega
        simp [h2, hia]
  rw [heq, hvec]; simp

private lemma matchInSortKey_B {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (j : Fin N_B) (hj : i.1 = N_A + j.1) :
    matchInSortKey actA keyAbits valA actB keyBbits valB i =
      (if !actB j then 2 ^ (lkey + 1) else 0) + 2 * bitsToNat (keyBbits j) + 1 := by
  have hA : ¬ (i.1 < N_A) := by omega
  have hB : i.1 < N_A + N_B := by omega
  have hvec := bitsToNat_sortKey (!actB j) true (keyBbits j)
  unfold matchInSortKey
  have heq : (fun b : Fin (lkey + 2) =>
        matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩) =
      (fun b : Fin (lkey + 2) =>
        if hb0 : b.1 = 0 then true
        else if hb : b.1 ≤ lkey then keyBbits j ⟨b.1 - 1, by omega⟩
        else !actB j) := by
    funext b; unfold matchInRec; rw [dif_neg hA, dif_pos hB]
    have hbl : b.1 < lkey + 2 := b.2
    have hij : (⟨i.1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
    by_cases h0 : b.1 = 0
    · simp [h0]
    · by_cases h1 : b.1 ≤ lkey
      · simp [h0, h1, hij]
      · have h2 : b.1 = lkey + 1 := by omega
        simp [h2, hij]
  rw [heq, hvec]; simp

private lemma matchInSortKey_pad {N_A N_B lkey v h : ℕ}
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (i : Fin (2 ^ h)) (hpad : N_A + N_B ≤ i.1) :
    matchInSortKey actA keyAbits valA actB keyBbits valB i = 2 ^ (lkey + 1) := by
  have hA : ¬ (i.1 < N_A) := by omega
  have hB : ¬ (i.1 < N_A + N_B) := by omega
  have hvec := bitsToNat_sortKey true false (fun _ : Fin lkey => false)
  unfold matchInSortKey
  have heq : (fun b : Fin (lkey + 2) =>
        matchInRec actA keyAbits valA actB keyBbits valB i ⟨b.1, by omega⟩) =
      (fun b : Fin (lkey + 2) =>
        if hb0 : b.1 = 0 then false
        else if hb : b.1 ≤ lkey then false
        else true) := by
    funext b; unfold matchInRec; rw [dif_neg hA, dif_neg hB]
    have hbl : b.1 < lkey + 2 := b.2
    by_cases h0 : b.1 = 0
    · simp [h0]
    · by_cases h1 : b.1 ≤ lkey
      · have hne : b.1 ≠ lkey + 1 := by omega
        simp [h0, h1, hne]
      · have h2 : b.1 = lkey + 1 := by omega
        simp [h2]
  rw [heq, hvec, bitsToNat_zero]; simp

/-- Pure combinatorial equivalence between adjacent-pair invariants on sorted records and 1-to-1 key/value matching. -/
private lemma matchPairs_spec_iff {N_A N_B lkey v h : ℕ}
    (hh : 1 ≤ h) (hNAB_le : N_A + N_B ≤ 2 ^ h)
    (actA : Fin N_A → Bool) (keyAbits : Fin N_A → Fin lkey → Bool) (valA : Fin N_A → Fin v → Bool)
    (actB : Fin N_B → Bool) (keyBbits : Fin N_B → Fin lkey → Bool) (valB : Fin N_B → Fin v → Bool)
    (π0 : Fin (2 ^ h) ≃ Fin (2 ^ h))
    (hπ0 : ∀ i j : Fin (2 ^ h), i < j →
      matchInSortKey actA keyAbits valA actB keyBbits valB (π0 i) <
        matchInSortKey actA keyAbits valA actB keyBbits valB (π0 j) ∨
      (matchInSortKey actA keyAbits valA actB keyBbits valB (π0 i) =
        matchInSortKey actA keyAbits valA actB keyBbits valB (π0 j) ∧ π0 i < π0 j)) :
    let half : ℕ := 2 ^ (h - 1)
    let htwo : 2 * half = 2 ^ h := by
      have : 2 ^ h = 2 ^ (h - 1 + 1) := by congr 1; omega
      rw [this, pow_succ, Nat.mul_comm]
    let idxE (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1, by omega⟩
    let idxO (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1 + 1, by omega⟩
    let outRec0 (r : Fin (2 ^ h)) (b : Fin (lkey + 2 + v)) : Bool :=
      matchInRec actA keyAbits valA actB keyBbits valB (π0 r) b
    ((∀ k : Fin half,
        outRec0 (idxO k) ⟨lkey + 1, by omega⟩ = outRec0 (idxE k) ⟨lkey + 1, by omega⟩) ∧
      (∀ k : Fin half, outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false →
        outRec0 (idxE k) ⟨0, by omega⟩ = false ∧
        outRec0 (idxO k) ⟨0, by omega⟩ = true ∧
        (∀ b : Fin lkey,
          outRec0 (idxE k) ⟨b.1 + 1, by omega⟩ = outRec0 (idxO k) ⟨b.1 + 1, by omega⟩) ∧
        (∀ b : Fin v,
          outRec0 (idxE k) ⟨lkey + 2 + b.1, by omega⟩ = outRec0 (idxO k) ⟨lkey + 2 + b.1, by omega⟩)) ∧
      (∀ (k : Fin half) (hk : k.1 + 1 < half),
        outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨lkey + 1, by omega⟩ = false →
          outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false ∧
          bitsToNat (fun b : Fin lkey => outRec0 (idxE k) ⟨b.1 + 1, by omega⟩) <
          bitsToNat (fun b : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by omega⟩))) ↔
    ((∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true →
        bitsToNat (keyAbits i₁) = bitsToNat (keyAbits i₂) → i₁ = i₂) ∧
      (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true →
        bitsToNat (keyBbits j₁) = bitsToNat (keyBbits j₂) → j₁ = j₂) ∧
      (∀ i : Fin N_A, actA i = true →
        ∃ j : Fin N_B, actB j = true ∧
          bitsToNat (keyBbits j) = bitsToNat (keyAbits i) ∧ valB j = valA i) ∧
      (∀ j : Fin N_B, actB j = true →
        ∃ i : Fin N_A, actA i = true ∧
          bitsToNat (keyAbits i) = bitsToNat (keyBbits j) ∧ valA i = valB j)) := by
  intro half htwo idxE idxO outRec0
  let inSortKey := @matchInSortKey N_A N_B lkey v h actA keyAbits valA actB keyBbits valB
  have hInAct : ∀ r : Fin (2 ^ h),
      outRec0 r ⟨lkey + 1, by omega⟩ = false ↔
      (∃ (i : Fin N_A), (π0 r).1 = i.1 ∧ actA i = true) ∨
      (∃ (j : Fin N_B), (π0 r).1 = N_A + j.1 ∧ actB j = true) := by
    intro r; dsimp only [outRec0]; unfold matchInRec
    by_cases hA : (π0 r).1 < N_A
    · rw [dif_pos hA]
      have h1 : lkey + 1 ≠ 0 := by omega
      have h2 : ¬ (lkey + 1 ≤ lkey) := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.not_eq_false']
      constructor
      · intro ha; exact Or.inl ⟨⟨(π0 r).1, hA⟩, rfl, ha⟩
      · rintro (⟨i, hi, ha⟩ | ⟨j, hj, _⟩)
        · have : (⟨(π0 r).1, hA⟩ : Fin N_A) = i := Fin.ext hi
          rw [this]; exact ha
        · omega
    · rw [dif_neg hA]
      by_cases hB : (π0 r).1 < N_A + N_B
      · rw [dif_pos hB]
        have h1 : lkey + 1 ≠ 0 := by omega
        have h2 : ¬ (lkey + 1 ≤ lkey) := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Bool.not_eq_false']
        constructor
        · intro hb; exact Or.inr ⟨⟨(π0 r).1 - N_A, by omega⟩, by dsimp only; omega, hb⟩
        · rintro (⟨i, hi, _⟩ | ⟨j, hj, hb⟩)
          · omega
          · have : (⟨(π0 r).1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
            rw [this]; exact hb
      · rw [dif_neg hB]
        simp only [decide_true, Bool.true_eq_false, false_iff, not_or, not_exists, not_and]
        exact ⟨fun i hi _ => hA (hi ▸ i.2), fun j hj _ => hB (by omega)⟩
  have hOutSideA : ∀ (r : Fin (2 ^ h)) (i : Fin N_A), (π0 r).1 = i.1 →
      outRec0 r ⟨0, by omega⟩ = false ∧
      (∀ b : Fin lkey, outRec0 r ⟨b.1 + 1, by omega⟩ = keyAbits i b) ∧
      (∀ b : Fin v, outRec0 r ⟨lkey + 2 + b.1, by omega⟩ = valA i b) := by
    intro r i hi
    have hA : (π0 r).1 < N_A := hi ▸ i.2
    have hia : (⟨(π0 r).1, hA⟩ : Fin N_A) = i := Fin.ext hi
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [outRec0]; unfold matchInRec; rw [dif_pos hA]; simp
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_pos hA]
      have h1 : b.1 + 1 ≠ 0 := by omega
      have h2 : b.1 + 1 ≤ lkey := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hia]
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_pos hA]
      have h1 : lkey + 2 + b.1 ≠ 0 := by omega
      have h2 : ¬ (lkey + 2 + b.1 ≤ lkey) := by omega
      have h3 : lkey + 2 + b.1 ≠ lkey + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hia]
  have hOutSideB : ∀ (r : Fin (2 ^ h)) (j : Fin N_B), (π0 r).1 = N_A + j.1 →
      outRec0 r ⟨0, by omega⟩ = true ∧
      (∀ b : Fin lkey, outRec0 r ⟨b.1 + 1, by omega⟩ = keyBbits j b) ∧
      (∀ b : Fin v, outRec0 r ⟨lkey + 2 + b.1, by omega⟩ = valB j b) := by
    intro r j hj
    have hA : ¬ ((π0 r).1 < N_A) := by omega
    have hB : (π0 r).1 < N_A + N_B := by omega
    have hjb : (⟨(π0 r).1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [outRec0]; unfold matchInRec; rw [dif_neg hA, dif_pos hB]; simp
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_neg hA, dif_pos hB]
      have h1 : b.1 + 1 ≠ 0 := by omega
      have h2 : b.1 + 1 ≤ lkey := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel, hjb]
    · intro b; dsimp only [outRec0]; unfold matchInRec; rw [dif_neg hA, dif_pos hB]
      have h1 : lkey + 2 + b.1 ≠ 0 := by omega
      have h2 : ¬ (lkey + 2 + b.1 ≤ lkey) := by omega
      have h3 : lkey + 2 + b.1 ≠ lkey + 1 := by omega
      simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left, hjb]
  constructor
  · rintro ⟨hOeq, hPair, hNext⟩
    have hStrictEven : ∀ k₁ k₂ : Fin half, k₁ < k₂ →
        outRec0 (idxE k₂) ⟨lkey + 1, by omega⟩ = false →
        outRec0 (idxE k₁) ⟨lkey + 1, by omega⟩ = false ∧
        bitsToNat (fun b : Fin lkey => outRec0 (idxE k₁) ⟨b.1 + 1, by omega⟩) <
        bitsToNat (fun b : Fin lkey => outRec0 (idxE k₂) ⟨b.1 + 1, by omega⟩) := by
      intro k₁ k₂ hlt hact₂
      cases k₂ with | mk n₂ hn₂ =>
      induction n₂ with
      | zero => exact absurd hlt (by simp [Fin.lt_def])
      | succ m ih =>
        obtain ⟨hmAct, hmLt⟩ := hNext ⟨m, by omega⟩ hn₂ hact₂
        by_cases heq : k₁.1 = m
        · have hk1 : k₁ = ⟨m, by omega⟩ := Fin.ext heq
          rw [hk1]; exact ⟨hmAct, hmLt⟩
        · have hlt' : k₁ < ⟨m, by omega⟩ := by simp only [Fin.lt_def] at hlt ⊢; omega
          obtain ⟨h1Act, h1Lt⟩ := ih (by omega) hlt' hmAct
          exact ⟨h1Act, lt_trans h1Lt hmLt⟩
    have hA_even : ∀ i : Fin N_A, actA i = true →
        ∃ k : Fin half, π0 (idxE k) = ⟨i.1, by omega⟩ ∧
          outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
      intro i ha
      let r := π0.symm ⟨i.1, by omega⟩
      have hπr : π0 r = ⟨i.1, by omega⟩ := π0.apply_symm_apply _
      have hact : outRec0 r ⟨lkey + 1, by omega⟩ = false :=
        (hInAct r).mpr (Or.inl ⟨i, by simp [hπr], ha⟩)
      have hside : outRec0 r ⟨0, by omega⟩ = false :=
        (hOutSideA r i (by simp [hπr])).1
      let k : Fin half := ⟨r.1 / 2, by omega⟩
      by_cases hev : r.1 % 2 = 0
      · have hr : r = idxE k := Fin.ext (by dsimp only [idxE, k]; omega)
        rw [hr] at hπr hact; exact ⟨k, hπr, hact⟩
      · have hr : r = idxO k := Fin.ext (by dsimp only [idxO, k]; omega)
        rw [hr] at hact hside
        have hactE : outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
          rw [← hOeq k]; exact hact
        have hOtrue := (hPair k hactE).2.1
        rw [hside] at hOtrue; exact absurd hOtrue (by decide)
    have hB_odd : ∀ j : Fin N_B, actB j = true →
        ∃ k : Fin half, π0 (idxO k) = ⟨N_A + j.1, by omega⟩ ∧
          outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
      intro j hb
      let r := π0.symm ⟨N_A + j.1, by omega⟩
      have hπr : π0 r = ⟨N_A + j.1, by omega⟩ := π0.apply_symm_apply _
      have hact : outRec0 r ⟨lkey + 1, by omega⟩ = false :=
        (hInAct r).mpr (Or.inr ⟨j, by simp [hπr], hb⟩)
      have hside : outRec0 r ⟨0, by omega⟩ = true :=
        (hOutSideB r j (by simp [hπr])).1
      let k : Fin half := ⟨r.1 / 2, by omega⟩
      by_cases hev : r.1 % 2 = 0
      · have hr : r = idxE k := Fin.ext (by dsimp only [idxE, k]; omega)
        rw [hr] at hact hside
        have hEfalse := (hPair k hact).1
        rw [hside] at hEfalse; exact absurd hEfalse (by decide)
      · have hr : r = idxO k := Fin.ext (by dsimp only [idxO, k]; omega)
        rw [hr] at hπr hact
        have hactE : outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = false := by
          rw [← hOeq k]; exact hact
        exact ⟨k, hπr, hactE⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ ha₁ ha₂ hkeq
      obtain ⟨k₁, hπ₁, hact₁⟩ := hA_even i₁ ha₁
      obtain ⟨k₂, hπ₂, hact₂⟩ := hA_even i₂ ha₂
      have hkb₁ : (fun b : Fin lkey => outRec0 (idxE k₁) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₁ := funext (hOutSideA (idxE k₁) i₁ (by simp [hπ₁])).2.1
      have hkb₂ : (fun b : Fin lkey => outRec0 (idxE k₂) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₂ := funext (hOutSideA (idxE k₂) i₂ (by simp [hπ₂])).2.1
      have hk12 : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · have := (hStrictEven k₁ k₂ hlt hact₂).2; rw [hkb₁, hkb₂] at this; omega
        · exact heq
        · have := (hStrictEven k₂ k₁ hgt hact₁).2; rw [hkb₁, hkb₂] at this; omega
      subst hk12
      exact Fin.ext (by have := hπ₁.symm.trans hπ₂; simpa using congrArg Fin.val this)
    · intro j₁ j₂ hb₁ hb₂ hkeq
      obtain ⟨k₁, hπ₁, hact₁⟩ := hB_odd j₁ hb₁
      obtain ⟨k₂, hπ₂, hact₂⟩ := hB_odd j₂ hb₂
      have hkb₁ : (fun b : Fin lkey => outRec0 (idxE k₁) ⟨b.1 + 1, by omega⟩) =
          keyBbits j₁ := funext fun b =>
        ((hPair k₁ hact₁).2.2.1 b).trans ((hOutSideB (idxO k₁) j₁ (by simp [hπ₁])).2.1 b)
      have hkb₂ : (fun b : Fin lkey => outRec0 (idxE k₂) ⟨b.1 + 1, by omega⟩) =
          keyBbits j₂ := funext fun b =>
        ((hPair k₂ hact₂).2.2.1 b).trans ((hOutSideB (idxO k₂) j₂ (by simp [hπ₂])).2.1 b)
      have hk12 : k₁ = k₂ := by
        rcases lt_trichotomy k₁ k₂ with hlt | heq | hgt
        · have := (hStrictEven k₁ k₂ hlt hact₂).2; rw [hkb₁, hkb₂] at this; omega
        · exact heq
        · have := (hStrictEven k₂ k₁ hgt hact₁).2; rw [hkb₁, hkb₂] at this; omega
      subst hk12
      exact Fin.ext (by have := hπ₁.symm.trans hπ₂; have hval := congrArg Fin.val this; simp at hval; omega)
    · intro i ha
      obtain ⟨k, hπE, hactE⟩ := hA_even i ha
      have hactO : outRec0 (idxO k) ⟨lkey + 1, by omega⟩ = false := by
        rw [hOeq k]; exact hactE
      have hsideO := (hPair k hactE).2.1
      rcases (hInAct (idxO k)).mp hactO with ⟨i', hi', _⟩ | ⟨j, hj, hbj⟩
      · have := (hOutSideA (idxO k) i' hi').1; rw [hsideO] at this; exact absurd this (by decide)
      · refine ⟨j, hbj, ?_, ?_⟩
        · congr 1; funext b
          rw [← (hOutSideB (idxO k) j hj).2.1 b, ← (hPair k hactE).2.2.1 b,
              (hOutSideA (idxE k) i (by simp [hπE])).2.1 b]
        · funext b
          rw [← (hOutSideB (idxO k) j hj).2.2 b, ← (hPair k hactE).2.2.2 b,
              (hOutSideA (idxE k) i (by simp [hπE])).2.2 b]
    · intro j hb
      obtain ⟨k, hπO, hactE⟩ := hB_odd j hb
      have hsideE := (hPair k hactE).1
      rcases (hInAct (idxE k)).mp hactE with ⟨i, hi, hai⟩ | ⟨j', hj', _⟩
      · refine ⟨i, hai, ?_, ?_⟩
        · congr 1; funext b
          rw [← (hOutSideA (idxE k) i hi).2.1 b, (hPair k hactE).2.2.1 b,
              (hOutSideB (idxO k) j (by simp [hπO])).2.1 b]
        · funext b
          rw [← (hOutSideA (idxE k) i hi).2.2 b, (hPair k hactE).2.2.2 b,
              (hOutSideB (idxO k) j (by simp [hπO])).2.2 b]
      · have := (hOutSideB (idxE k) j' hj').1; rw [hsideE] at this; exact absurd this (by decide)
  · rintro ⟨hInjA, hInjB, hAB, hBA⟩
    let actASet : Finset (Fin N_A) := Finset.univ.filter fun i => actA i = true
    let actBSet : Finset (Fin N_B) := Finset.univ.filter fun j => actB j = true
    have hKey_lt_iff : ∀ r : Fin (2 ^ h),
        inSortKey (π0 r) < 2 ^ (lkey + 1) ↔ outRec0 r ⟨lkey + 1, by omega⟩ = false := by
      intro r
      rw [hInAct r]
      by_cases hA : (π0 r).1 < N_A
      · let a : Fin N_A := ⟨(π0 r).1, hA⟩
        have hk := matchInSortKey_A actA keyAbits valA actB keyBbits valB (π0 r) a rfl
        have hlt : 2 * bitsToNat (keyAbits a) < 2 ^ (lkey + 1) := by
          have := bitsToNat_lt (keyAbits a); rw [pow_succ]; omega
        change matchInSortKey _ _ _ _ _ _ (π0 r) < _ ↔ _
        rw [hk]
        by_cases ha : actA a = true
        · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
          exact ⟨fun _ => Or.inl ⟨a, rfl, ha⟩, fun _ => hlt⟩
        · have haf : actA a = false := Bool.eq_false_iff.mpr ha
          simp only [haf, Bool.not_false, ↓reduceIte]
          constructor
          · intro h; omega
          · rintro (⟨i, hi, hai⟩ | ⟨j, hj, _⟩)
            · have : i = a := Fin.ext hi.symm
              subst this; exact absurd hai ha
            · omega
      · by_cases hB : (π0 r).1 < N_A + N_B
        · let j0 : Fin N_B := ⟨(π0 r).1 - N_A, by omega⟩
          have hj0 : (π0 r).1 = N_A + j0.1 := by dsimp only [j0]; omega
          have hk := matchInSortKey_B actA keyAbits valA actB keyBbits valB (π0 r) j0 hj0
          have hlt : 2 * bitsToNat (keyBbits j0) + 1 < 2 ^ (lkey + 1) := by
            have := bitsToNat_lt (keyBbits j0); rw [pow_succ]; omega
          change matchInSortKey _ _ _ _ _ _ (π0 r) < _ ↔ _
          rw [hk]
          by_cases hb : actB j0 = true
          · simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ⟨fun _ => Or.inr ⟨j0, hj0, hb⟩, fun _ => hlt⟩
          · have hbf : actB j0 = false := Bool.eq_false_iff.mpr hb
            simp only [hbf, Bool.not_false, ↓reduceIte]
            constructor
            · intro h; omega
            · rintro (⟨i, hi, _⟩ | ⟨j, hj, hbj⟩)
              · omega
              · have : j = j0 := Fin.ext (by dsimp only [j0]; omega)
                subst this; exact absurd hbj hb
        · have hk := matchInSortKey_pad actA keyAbits valA actB keyBbits valB (π0 r) (by omega)
          change matchInSortKey _ _ _ _ _ _ (π0 r) < _ ↔ _
          rw [hk]
          constructor
          · intro h; omega
          · rintro (⟨i, hi, _⟩ | ⟨j, hj, _⟩)
            · exact absurd (hi ▸ i.2) hA
            · exact absurd (by omega) hB
    have hBcard : actBSet.card = actASet.card := by
      refine Finset.card_bij (fun j hj => (hBA j (Finset.mem_filter.mp hj).2).choose) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hBA j (Finset.mem_filter.mp hj).2).choose_spec.1⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 := (hBA j₁ (Finset.mem_filter.mp hj₁).2).choose_spec
        have h2 := (hBA j₂ (Finset.mem_filter.mp hj₂).2).choose_spec
        rw [heq] at h1
        exact hInjB j₁ j₂ (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 (h1.2.1.symm.trans h2.2.1)
      · intro i hi
        obtain ⟨j, hbj, hkj, _⟩ := hAB i (Finset.mem_filter.mp hi).2
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩, ?_⟩
        have hspec := (hBA j hbj).choose_spec
        exact hInjA _ i hspec.1 (Finset.mem_filter.mp hi).2 (hspec.2.1.trans hkj)
    let m : ℕ := actASet.card
    have htotAct : (Finset.univ.filter fun r : Fin (2 ^ h) =>
        outRec0 r ⟨lkey + 1, by omega⟩ = false).card = 2 * m := by
      let sA := Finset.univ.filter fun r : Fin (2 ^ h) =>
        ∃ i : Fin N_A, (π0 r).1 = i.1 ∧ actA i = true
      let sB := Finset.univ.filter fun r : Fin (2 ^ h) =>
        ∃ j : Fin N_B, (π0 r).1 = N_A + j.1 ∧ actB j = true
      have hunion : (Finset.univ.filter fun r : Fin (2 ^ h) =>
          outRec0 r ⟨lkey + 1, by omega⟩ = false) = sA ∪ sB := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, sA, sB]
        exact hInAct r
      have hdisj : Disjoint sA sB := by
        rw [Finset.disjoint_left]
        intro r hrA hrB
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sA, sB] at hrA hrB
        obtain ⟨i, hi, _⟩ := hrA; obtain ⟨j, hj, _⟩ := hrB; omega
      have hcA : sA.card = m := by
        refine Finset.card_bij (fun r hr => ⟨(π0 r).1, by
            obtain ⟨i, hi, _⟩ := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_
        · intro r hr
          obtain ⟨i, hi, hai⟩ := (Finset.mem_filter.mp hr).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : (⟨(π0 r).1, by omega⟩ : Fin N_A) = i := Fin.ext hi
          rw [this]; exact hai
        · intro r₁ _ r₂ _ heq
          exact π0.injective (Fin.ext (by have := congrArg Fin.val heq; exact this))
        · intro i hi
          refine ⟨π0.symm ⟨i.1, by omega⟩, ?_, Fin.ext (by simp)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, by simp, (Finset.mem_filter.mp hi).2⟩
      have hcB : sB.card = actBSet.card := by
        refine Finset.card_bij (fun r hr => ⟨(π0 r).1 - N_A, by
            obtain ⟨j, hj, _⟩ := (Finset.mem_filter.mp hr).2; omega⟩) ?_ ?_ ?_
        · intro r hr
          obtain ⟨j, hj, hbj⟩ := (Finset.mem_filter.mp hr).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : (⟨(π0 r).1 - N_A, by omega⟩ : Fin N_B) = j := Fin.ext (by dsimp only; omega)
          rw [this]; exact hbj
        · intro r₁ hr₁ r₂ hr₂ heq
          obtain ⟨j₁, hj₁, _⟩ := (Finset.mem_filter.mp hr₁).2
          obtain ⟨j₂, hj₂, _⟩ := (Finset.mem_filter.mp hr₂).2
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact π0.injective (Fin.ext (by omega))
        · intro j hj
          refine ⟨π0.symm ⟨N_A + j.1, by omega⟩, ?_, Fin.ext (by simp)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, by simp, (Finset.mem_filter.mp hj).2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcA, hcB, hBcard]; omega
    have hActPrefix : ∀ r : Fin (2 ^ h),
        outRec0 r ⟨lkey + 1, by omega⟩ = false ↔ r.1 < 2 * m := by
      have hmono : ∀ r₁ r₂ : Fin (2 ^ h), r₁ < r₂ →
          outRec0 r₂ ⟨lkey + 1, by omega⟩ = false →
          outRec0 r₁ ⟨lkey + 1, by omega⟩ = false := by
        intro r₁ r₂ hlt hr2
        rw [← hKey_lt_iff] at hr2 ⊢
        rcases hπ0 r₁ r₂ hlt with h | ⟨he, _⟩ <;> dsimp only [inSortKey] at * <;> omega
      intro r
      constructor
      · intro hr
        by_contra hge
        have hge' : 2 * m ≤ r.1 := Nat.le_of_not_lt hge
        have hsub : Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 ≤ r.1) ⊆
            Finset.univ.filter (fun r' : Fin (2 ^ h) => outRec0 r' ⟨lkey + 1, by omega⟩ = false) := by
          intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          by_cases he : r' = r
          · exact he ▸ hr
          · exact hmono r' r (lt_of_le_of_ne hr' he) hr
        have hc := Finset.card_le_card hsub
        have hcL : (Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 ≤ r.1)).card = r.1 + 1 := by
          have hfs : Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 ≤ r.1) =
              Finset.attachFin (Finset.range (r.1 + 1)) (fun a ha => by
                have := Finset.mem_range.mp ha; omega) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]; exact Nat.lt_succ_iff.symm
          rw [hfs, Finset.card_attachFin, Finset.card_range]
        rw [hcL, htotAct] at hc; omega
      · intro hlt
        by_contra hnot
        have hsub : Finset.univ.filter (fun r' : Fin (2 ^ h) => outRec0 r' ⟨lkey + 1, by omega⟩ = false) ⊆
            Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 < r.1) := by
          intro r' hr'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr' ⊢
          by_contra hge
          have hge' : r.1 ≤ r'.1 := Nat.le_of_not_lt hge
          by_cases he : r = r'
          · exact hnot (he ▸ hr')
          · exact hnot (hmono r r' (lt_of_le_of_ne hge' he) hr')
        have hc := Finset.card_le_card hsub
        have hcR : (Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 < r.1)).card = r.1 := by
          have hfs : Finset.univ.filter (fun r' : Fin (2 ^ h) => r'.1 < r.1) =
              Finset.attachFin (Finset.range r.1) (fun a ha => lt_trans (Finset.mem_range.mp ha) r.2) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
              Finset.mem_range]
          rw [hfs, Finset.card_attachFin, Finset.card_range]
        rw [htotAct, hcR] at hc; omega
    have hKeyA : ∀ (r : Fin (2 ^ h)) (i : Fin N_A), (π0 r).1 = i.1 → actA i = true →
        inSortKey (π0 r) = 2 * bitsToNat (keyAbits i) := by
      intro r i hi ha
      change matchInSortKey _ _ _ _ _ _ (π0 r) = _
      rw [matchInSortKey_A actA keyAbits valA actB keyBbits valB (π0 r) i hi, ha]; simp
    have hKeyB : ∀ (r : Fin (2 ^ h)) (j : Fin N_B), (π0 r).1 = N_A + j.1 → actB j = true →
        inSortKey (π0 r) = 2 * bitsToNat (keyBbits j) + 1 := by
      intro r j hj hb
      change matchInSortKey _ _ _ _ _ _ (π0 r) = _
      rw [matchInSortKey_B actA keyAbits valA actB keyBbits valB (π0 r) j hj, hb]; simp
    have hActStrict : ∀ r₁ r₂ : Fin (2 ^ h), r₁ < r₂ → r₂.1 < 2 * m →
        inSortKey (π0 r₁) < inSortKey (π0 r₂) := by
      intro r₁ r₂ hlt hr₂
      have h1 := (hActPrefix r₁).mpr (by have : r₁.1 < r₂.1 := hlt; omega)
      have h2 := (hActPrefix r₂).mpr hr₂
      rcases hπ0 r₁ r₂ hlt with h | ⟨he, hltπ⟩
      · exact h
      · exfalso
        have hne : π0 r₁ ≠ π0 r₂ := ne_of_lt hltπ
        rcases (hInAct r₁).mp h1 with ⟨i₁, hi₁, ha₁⟩ | ⟨j₁, hj₁, hb₁⟩ <;>
        rcases (hInAct r₂).mp h2 with ⟨i₂, hi₂, ha₂⟩ | ⟨j₂, hj₂, hb₂⟩
        · have hk1 := hKeyA r₁ i₁ hi₁ ha₁
          have hk2 := hKeyA r₂ i₂ hi₂ ha₂
          have hiEq := hInjA i₁ i₂ ha₁ ha₂ (by dsimp only [inSortKey] at hk1 hk2; omega)
          exact hne (Fin.ext (by omega))
        · have hk1 := hKeyA r₁ i₁ hi₁ ha₁
          have hk2 := hKeyB r₂ j₂ hj₂ hb₂
          dsimp only [inSortKey] at hk1 hk2; omega
        · have hk1 := hKeyB r₁ j₁ hj₁ hb₁
          have hk2 := hKeyA r₂ i₂ hi₂ ha₂
          dsimp only [inSortKey] at hk1 hk2; omega
        · have hk1 := hKeyB r₁ j₁ hj₁ hb₁
          have hk2 := hKeyB r₂ j₂ hj₂ hb₂
          have hjEq := hInjB j₁ j₂ hb₁ hb₂ (by dsimp only [inSortKey] at hk1 hk2; omega)
          exact hne (Fin.ext (by omega))
    have hPairAt : ∀ k : Fin half, k.1 < m →
        ∃ (i : Fin N_A) (j : Fin N_B),
          (π0 (idxE k)).1 = i.1 ∧ actA i = true ∧
          (π0 (idxO k)).1 = N_A + j.1 ∧ actB j = true ∧
          bitsToNat (keyBbits j) = bitsToNat (keyAbits i) ∧ valB j = valA i := by
      intro k hk
      cases k with | mk kv hkv =>
      induction kv with
      | zero =>
        dsimp only at hk
        have h0act := (hActPrefix (idxE ⟨0, hkv⟩)).mpr (by dsimp only [idxE]; omega)
        rcases (hInAct (idxE ⟨0, hkv⟩)).mp h0act with ⟨i, hi, hai⟩ | ⟨j, hj, hbj⟩
        · obtain ⟨j, hbj, hkj, hvj⟩ := hAB i hai
          let rB := π0.symm ⟨N_A + j.1, by omega⟩
          have hπrB : π0 rB = ⟨N_A + j.1, by omega⟩ := π0.apply_symm_apply _
          have hrB_act : rB.1 < 2 * m :=
            (hActPrefix rB).mp ((hInAct rB).mpr (Or.inr ⟨j, by simp [hπrB], hbj⟩))
          have hk0 := hKeyA (idxE ⟨0, hkv⟩) i hi hai
          have hkB : inSortKey (π0 rB) = 2 * bitsToNat (keyAbits i) + 1 := by
            rw [hKeyB rB j (by simp [hπrB]) hbj, hkj]
          have hrB_eq : rB = idxO ⟨0, hkv⟩ := by
            have hrB_pos : 0 < rB.1 := by
              by_contra hc; have h0 : rB = idxE ⟨0, hkv⟩ := Fin.ext (by dsimp only [idxE]; omega)
              rw [h0, hk0] at hkB; omega
            by_contra hne
            have hgt : idxO ⟨0, hkv⟩ < rB := by
              have hne1 : (idxO ⟨0, hkv⟩).1 ≠ rB.1 := fun h => hne (Fin.ext h.symm)
              show (idxO ⟨0, hkv⟩).1 < rB.1; dsimp only [idxO] at hne1 ⊢; omega
            have h1 := hActStrict (idxE ⟨0, hkv⟩) (idxO ⟨0, hkv⟩)
              (by show (idxE ⟨0, hkv⟩).1 < (idxO ⟨0, hkv⟩).1; dsimp only [idxE, idxO]; omega)
              (by dsimp only [idxO]; omega)
            have h2 := hActStrict (idxO ⟨0, hkv⟩) rB hgt hrB_act
            omega
          rw [hrB_eq] at hπrB
          exact ⟨i, j, hi, hai, by rw [hπrB], hbj, hkj, hvj⟩
        · exfalso
          obtain ⟨i, hai, hki, _⟩ := hBA j hbj
          let rA := π0.symm ⟨i.1, by omega⟩
          have hπrA : π0 rA = ⟨i.1, by omega⟩ := π0.apply_symm_apply _
          have hk0 := hKeyB (idxE ⟨0, hkv⟩) j hj hbj
          have hkA : inSortKey (π0 rA) = 2 * bitsToNat (keyBbits j) := by
            rw [hKeyA rA i (by simp [hπrA]) hai, hki]
          have hrA_pos : idxE ⟨0, hkv⟩ < rA := by
            show (idxE ⟨0, hkv⟩).1 < rA.1; dsimp only [idxE]
            by_contra hc; have h0 : rA = idxE ⟨0, hkv⟩ := Fin.ext (by dsimp only [idxE]; omega)
            rw [h0, hk0] at hkA; omega
          have hrA_act : rA.1 < 2 * m :=
            (hActPrefix rA).mp ((hInAct rA).mpr (Or.inl ⟨i, by simp [hπrA], hai⟩))
          have := hActStrict (idxE ⟨0, hkv⟩) rA hrA_pos hrA_act
          omega
      | succ t ih =>
        dsimp only at hk
        obtain ⟨_, jPrev, _, _, hjPrev, hbjPrev, _, _⟩ := ih (by omega) (by dsimp only; omega)
        have hkPrevO := hKeyB (idxO ⟨t, by omega⟩) jPrev hjPrev hbjPrev
        have hEact := (hActPrefix (idxE ⟨t + 1, hkv⟩)).mpr (by dsimp only [idxE]; omega)
        rcases (hInAct (idxE ⟨t + 1, hkv⟩)).mp hEact with ⟨i, hi, hai⟩ | ⟨j, hj, hbj⟩
        · obtain ⟨j, hbj, hkj, hvj⟩ := hAB i hai
          let rB := π0.symm ⟨N_A + j.1, by omega⟩
          have hπrB : π0 rB = ⟨N_A + j.1, by omega⟩ := π0.apply_symm_apply _
          have hrB_act : rB.1 < 2 * m :=
            (hActPrefix rB).mp ((hInAct rB).mpr (Or.inr ⟨j, by simp [hπrB], hbj⟩))
          have hkE := hKeyA (idxE ⟨t + 1, hkv⟩) i hi hai
          have hkB : inSortKey (π0 rB) = 2 * bitsToNat (keyAbits i) + 1 := by
            rw [hKeyB rB j (by simp [hπrB]) hbj, hkj]
          have hrB_gt : idxE ⟨t + 1, hkv⟩ < rB := by
            by_contra hle
            have hle' : rB ≤ idxE ⟨t + 1, hkv⟩ := not_lt.mp hle
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have := hActStrict rB (idxE ⟨t + 1, hkv⟩) hlt (by dsimp only [idxE]; omega); omega
            · rw [heq, hkE] at hkB; omega
          have hrB_eq : rB = idxO ⟨t + 1, hkv⟩ := by
            by_contra hne
            have hgt : idxO ⟨t + 1, hkv⟩ < rB := by
              have hne' : (idxO ⟨t + 1, hkv⟩).1 ≠ rB.1 := fun h => hne (Fin.ext h.symm)
              have hlt' : (idxE ⟨t + 1, hkv⟩).1 < rB.1 := hrB_gt
              show (idxO ⟨t + 1, hkv⟩).1 < rB.1; dsimp only [idxE, idxO] at hne' hlt' ⊢; omega
            have h1 := hActStrict (idxE ⟨t + 1, hkv⟩) (idxO ⟨t + 1, hkv⟩)
              (by show (idxE ⟨t + 1, hkv⟩).1 < (idxO ⟨t + 1, hkv⟩).1; dsimp only [idxE, idxO]; omega)
              (by dsimp only [idxO]; omega)
            have h2 := hActStrict (idxO ⟨t + 1, hkv⟩) rB hgt hrB_act
            omega
          rw [hrB_eq] at hπrB
          exact ⟨i, j, hi, hai, by rw [hπrB], hbj, hkj, hvj⟩
        · exfalso
          obtain ⟨i, hai, hki, _⟩ := hBA j hbj
          let rA := π0.symm ⟨i.1, by omega⟩
          have hπrA : π0 rA = ⟨i.1, by omega⟩ := π0.apply_symm_apply _
          have hrA_act : rA.1 < 2 * m :=
            (hActPrefix rA).mp ((hInAct rA).mpr (Or.inl ⟨i, by simp [hπrA], hai⟩))
          have hkE := hKeyB (idxE ⟨t + 1, hkv⟩) j hj hbj
          have hkA : inSortKey (π0 rA) = 2 * bitsToNat (keyBbits j) := by
            rw [hKeyA rA i (by simp [hπrA]) hai, hki]
          have hPrevLt : inSortKey (π0 (idxO ⟨t, by omega⟩)) < inSortKey (π0 (idxE ⟨t + 1, hkv⟩)) :=
            hActStrict (idxO ⟨t, by omega⟩) (idxE ⟨t + 1, hkv⟩)
              (by show (idxO ⟨t, by omega⟩).1 < (idxE ⟨t + 1, hkv⟩).1; dsimp only [idxO, idxE]; omega)
              (by dsimp only [idxE]; omega)
          have hgtPrev : inSortKey (π0 (idxO ⟨t, by omega⟩)) < inSortKey (π0 rA) := by omega
          have hrA_gt : idxO ⟨t, by omega⟩ < rA := by
            by_contra hle
            have hle' : rA ≤ idxO ⟨t, by omega⟩ := not_lt.mp hle
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have := hActStrict rA (idxO ⟨t, by omega⟩) hlt (by dsimp only [idxO]; omega); omega
            · rw [heq] at hgtPrev; exact lt_irrefl _ hgtPrev
          have hrA_lt : rA < idxE ⟨t + 1, hkv⟩ := by
            by_contra hle
            have hle' : idxE ⟨t + 1, hkv⟩ ≤ rA := not_lt.mp hle
            rcases lt_or_eq_of_le hle' with hlt | heq
            · have := hActStrict (idxE ⟨t + 1, hkv⟩) rA hlt hrA_act; omega
            · rw [← heq, hkE] at hkA; omega
          have h1 : (idxO ⟨t, by omega⟩).1 < rA.1 := hrA_gt
          have h2 : rA.1 < (idxE ⟨t + 1, hkv⟩).1 := hrA_lt
          dsimp only [idxO, idxE] at h1 h2; omega
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hkm : k.1 < m
      · rw [(hActPrefix (idxE k)).mpr (by dsimp only [idxE]; omega),
            (hActPrefix (idxO k)).mpr (by dsimp only [idxO]; omega)]
      · have h1 : outRec0 (idxE k) ⟨lkey + 1, by omega⟩ = true := by
          cases hc : outRec0 (idxE k) ⟨lkey + 1, by omega⟩
          · have := (hActPrefix (idxE k)).mp hc; dsimp only [idxE] at this; omega
          · rfl
        have h2 : outRec0 (idxO k) ⟨lkey + 1, by omega⟩ = true := by
          cases hc : outRec0 (idxO k) ⟨lkey + 1, by omega⟩
          · have := (hActPrefix (idxO k)).mp hc; dsimp only [idxO] at this; omega
          · rfl
        rw [h1, h2]
    · intro k hactE
      have hkm : k.1 < m := by
        have := (hActPrefix (idxE k)).mp hactE; dsimp only [idxE] at this; omega
      obtain ⟨i, j, hi, _, hj, _, hkj, hvj⟩ := hPairAt k hkm
      have hA := hOutSideA (idxE k) i hi
      have hB := hOutSideB (idxO k) j hj
      have hkbEq : keyBbits j = keyAbits i := bitsToNat_injective hkj
      refine ⟨hA.1, hB.1, fun b => ?_, fun b => ?_⟩
      · rw [hA.2.1 b, hB.2.1 b, hkbEq]
      · rw [hA.2.2 b, hB.2.2 b, hvj]
    · intro k hk hact'
      have hkm' : k.1 + 1 < m := by
        have := (hActPrefix (idxE ⟨k.1 + 1, hk⟩)).mp hact'; dsimp only [idxE] at this; omega
      have hactE := (hActPrefix (idxE k)).mpr (by dsimp only [idxE]; omega)
      obtain ⟨i₁, _, hi₁, ha₁, _, _, _, _⟩ := hPairAt k (by omega)
      obtain ⟨i₂, _, hi₂, ha₂, _, _, _, _⟩ := hPairAt ⟨k.1 + 1, hk⟩ hkm'
      have hlt := hActStrict (idxE k) (idxE ⟨k.1 + 1, hk⟩)
        (by show (idxE k).1 < (idxE ⟨k.1 + 1, hk⟩).1; dsimp only [idxE]; omega)
        (by dsimp only [idxE]; omega)
      have hk1 := hKeyA (idxE k) i₁ hi₁ ha₁
      have hk2 := hKeyA (idxE ⟨k.1 + 1, hk⟩) i₂ hi₂ ha₂
      have hkb1 : (fun b : Fin lkey => outRec0 (idxE k) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₁ := funext (hOutSideA (idxE k) i₁ hi₁).2.1
      have hkb2 : (fun b : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by omega⟩) =
          keyAbits i₂ := funext (hOutSideA (idxE ⟨k.1 + 1, hk⟩) i₂ hi₂).2.1
      rw [hkb1, hkb2]; exact ⟨hactE, by omega⟩

/-- Proof of Part 2 (`matchPairsFun` bound via `sortFun` + adjacent pair scan). -/
private lemma matchPairsFun_bound {K : Type} [Field K] (c : ℕ) (hc : 1 ≤ c)
    (C_s C_arith κ : ℝ) (hCs : 0 < C_s) (hCa : 1 ≤ C_arith) (hκ : 0 < κ)
    (hSort : ∀ h lkey v : ℕ, 1 ≤ h → lkey + v ≤ c * h →
      (netVol K (sortFun K h lkey v) : ℝ) ≤ C_s * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      (netVol K leFun : ℝ) ≤ C_arith * ((B + 1 : ℕ) : ℝ))
    (N_A N_B lkey v : ℕ)
    (hlv : lkey + v + 2 ≤ c * max 1 (Nat.clog 2 (N_A + N_B))) :
    let h : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
    let recW : ℕ := 1 + lkey + v
    let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
      let actA (i : Fin N_A) : Bool :=
        input ⟨i.1 * recW, by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      let keyA (i : Fin N_A) : ℕ :=
        bitsToNat fun b : Fin lkey =>
          input ⟨i.1 * recW + 1 + b.1, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      let valA (i : Fin N_A) (b : Fin v) : Bool :=
        input ⟨i.1 * recW + 1 + lkey + b.1, by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      let actB (j : Fin N_B) : Bool :=
        input ⟨(N_A + j.1) * recW, by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      let keyB (j : Fin N_B) : ℕ :=
        bitsToNat fun b : Fin lkey =>
          input ⟨(N_A + j.1) * recW + 1 + b.1, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      let valB (j : Fin N_B) (b : Fin v) : Bool :=
        input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
         (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
         (∀ i : Fin N_A, actA i = true →
           ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
         (∀ j : Fin N_B, actB j = true →
           ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
      then 1 else 0
    (netVol K matchPairsFun : ℝ) ≤
      (3 * C_s + 200 * (c : ℝ) * C_arith + 200 * (c : ℝ)) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
  intro h recW matchPairsFun
  have hh : 1 ≤ h := le_max_left 1 _
  have hNAB_le : N_A + N_B ≤ 2 ^ h := by
    calc N_A + N_B ≤ 2 ^ Nat.clog 2 (N_A + N_B) := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  let half : ℕ := 2 ^ (h - 1)
  have htwo_half : 2 * half = 2 ^ h := by
    dsimp only [half]
    have : 2 ^ h = 2 ^ (h - 1 + 1) := by congr 1; omega
    rw [this, pow_succ, Nat.mul_comm]
  let Kw : ℕ := lkey + 2
  let totW : ℕ := Kw + v
  have hKwv : Kw + v ≤ c * h := by dsimp only [Kw, h] at *; omega
  obtain ⟨N_sort, hNsT, hNsE, hNsSz⟩ := netVol_exists_optimal (sortFun K h Kw v)
  obtain ⟨N_eqK, hEqKT, hEqKE, hEqKSz⟩ := condEqVecNet_exists (K := K) lkey
  obtain ⟨N_eqV, hEqVT, hEqVE, hEqVSz⟩ := condEqVecNet_exists (K := K) v
  let leFunK : (Fin (2 * lkey + 1) → Bool) → K := fun x =>
    if x ⟨2 * lkey, by omega⟩ =
        decide (bitsToNat (fun i : Fin lkey => x ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin lkey => x ⟨lkey + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leFunK
  let idxE (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1, by omega⟩
  let idxO (k : Fin half) : Fin (2 ^ h) := ⟨2 * k.1 + 1, by omega⟩
  let inWire (i : Fin (2 ^ h)) (b : Fin totW) :
      MatchVar N_A N_B h totW half ⊕ Fin ((N_A + N_B) * recW) :=
    if hA : i.1 < N_A then
      if hb0 : b.1 = 0 then Sum.inl .vFalse
      else if hb : b.1 ≤ lkey then
        Sum.inr ⟨i.1 * recW + 1 + (b.1 - 1), by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      else if hbl : b.1 = lkey + 1 then Sum.inl (.vInA ⟨i.1, hA⟩)
      else
        Sum.inr ⟨i.1 * recW + 1 + lkey + (b.1 - Kw), by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW, Kw, totW] at h1 ⊢; omega⟩
    else if hB : i.1 < N_A + N_B then
      let j : Fin N_B := ⟨i.1 - N_A, by omega⟩
      if hb0 : b.1 = 0 then Sum.inl .vTrue
      else if hb : b.1 ≤ lkey then
        Sum.inr ⟨(N_A + j.1) * recW + 1 + (b.1 - 1), by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
      else if hbl : b.1 = lkey + 1 then Sum.inl (.vInB j)
      else
        Sum.inr ⟨(N_A + j.1) * recW + 1 + lkey + (b.1 - Kw), by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW, Kw, totW] at h1 ⊢; omega⟩
    else
      if b.1 = lkey + 1 then Sum.inl .vTrue else Sum.inl .vFalse
  let arity : MatchMod N_A N_B half → ℕ
    | .mFalse => 1
    | .mTrue => 1
    | .mNotA _ => 2
    | .mNotB _ => 2
    | .mSort => 2 ^ h * (2 * totW)
    | .mPairFlags _ => 3
    | .mPairSides _ => 3
    | .mPairEqK _ => 1 + 2 * lkey
    | .mPairEqV _ => 1 + 2 * v
    | .mLeNext _ => 2 * lkey + 1
    | .mNextChk _ => 3
  let net : ∀ m : MatchMod N_A N_B half, TensorNet K (arity m)
    | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
    | .mNotA _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
    | .mNotB _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
    | .mSort => N_sort
    | .mPairFlags _ => singleVertNet 3 (fun a => if a 1 = !a 0 ∧ a 2 = a 0 then 1 else 0)
    | .mPairSides _ => singleVertNet 3 (fun a => if a 0 = true → a 1 = false ∧ a 2 = true then 1 else 0)
    | .mPairEqK _ => N_eqK
    | .mPairEqV _ => N_eqV
    | .mLeNext _ => N_le
    | .mNextChk _ => singleVertNet 3 (fun a => if a 0 = true → a 1 = true ∧ a 2 = false then 1 else 0)
  let wire : ∀ m : MatchMod N_A N_B half,
      Fin (arity m) → MatchVar N_A N_B h totW half ⊕ Fin ((N_A + N_B) * recW)
    | .mFalse => fun _ => Sum.inl .vFalse
    | .mTrue => fun _ => Sum.inl .vTrue
    | .mNotA i => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨i.1 * recW, by
            have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        else Sum.inl (.vInA i)
    | .mNotB j => fun q =>
        if q.1 = 0 then
          Sum.inr ⟨(N_A + j.1) * recW, by
            have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        else Sum.inl (.vInB j)
    | .mSort => fun p =>
        let pr := finProdFinEquiv.symm p
        if hlt : pr.2.1 < totW then inWire pr.1 ⟨pr.2.1, hlt⟩
        else Sum.inl (.vOut pr.1 ⟨pr.2.1 - totW, by dsimp only [totW, Kw] at *; omega⟩)
    | .mPairFlags k => fun q =>
        if q.1 = 0 then Sum.inl (.vOut (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩)
        else if q.1 = 1 then Sum.inl (.vActE k)
        else Sum.inl (.vOut (idxO k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩)
    | .mPairSides k => fun q =>
        if q.1 = 0 then Sum.inl (.vActE k)
        else if q.1 = 1 then Sum.inl (.vOut (idxE k) ⟨0, by dsimp only [totW, Kw]; omega⟩)
        else Sum.inl (.vOut (idxO k) ⟨0, by dsimp only [totW, Kw]; omega⟩)
    | .mPairEqK k => fun q =>
        if hq0 : q.1 = 0 then Sum.inl (.vActE k)
        else if hq : q.1 < 1 + lkey then
          Sum.inl (.vOut (idxE k) ⟨q.1, by dsimp only [totW, Kw]; omega⟩)
        else
          Sum.inl (.vOut (idxO k) ⟨q.1 - lkey, by
            have hq_lt : q.1 < 1 + 2 * lkey := q.2; dsimp only [totW, Kw]; omega⟩)
    | .mPairEqV k => fun q =>
        if hq0 : q.1 = 0 then Sum.inl (.vActE k)
        else if hq : q.1 < 1 + v then
          Sum.inl (.vOut (idxE k) ⟨Kw + (q.1 - 1), by dsimp only [totW, Kw]; omega⟩)
        else
          Sum.inl (.vOut (idxO k) ⟨Kw + (q.1 - 1 - v), by
            have hq_lt : q.1 < 1 + 2 * v := q.2; dsimp only [totW, Kw]; omega⟩)
    | .mLeNext k => fun q =>
        if hk : k.1 + 1 < half then
          let k' : Fin half := ⟨k.1 + 1, hk⟩
          if hq1 : q.1 < lkey then
            Sum.inl (.vOut (idxE k') ⟨q.1 + 1, by dsimp only [totW, Kw]; omega⟩)
          else if hq2 : q.1 < 2 * lkey then
            Sum.inl (.vOut (idxE k) ⟨q.1 - lkey + 1, by dsimp only [totW, Kw]; omega⟩)
          else Sum.inl (.vLeN k)
        else
          if q.1 < 2 * lkey then Sum.inl .vFalse else Sum.inl (.vLeN k)
    | .mNextChk k => fun q =>
        if hk : k.1 + 1 < half then
          let k' : Fin half := ⟨k.1 + 1, hk⟩
          if q.1 = 0 then Sum.inl (.vActE k')
          else if q.1 = 1 then Sum.inl (.vActE k)
          else Sum.inl (.vLeN k)
        else Sum.inl .vFalse
  have hTriv : ∀ m : MatchMod N_A N_B half, (net m).isTrivalent := fun m => by
    cases m <;> dsimp only [arity, net] <;>
      first | exact singleVertNet_isTrivalent (by omega) _ | exact hNsT | exact hEqKT | exact hEqVT | exact hLeT
  obtain ⟨N, hNt, hNe, hNsz⟩ :=
    compileTrivModNet (MatchVar N_A N_B h totW half) (MatchMod N_A N_B half) arity net hTriv wire
  have hEq : N.eval = matchPairsFun := by
    funext x
    rw [hNe x]
    let actA (i : Fin N_A) : Bool :=
      x ⟨i.1 * recW, by
        have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyAbits (i : Fin N_A) (b : Fin lkey) : Bool :=
      x ⟨i.1 * recW + 1 + b.1, by
        have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valA (i : Fin N_A) (b : Fin v) : Bool :=
      x ⟨i.1 * recW + 1 + lkey + b.1, by
        have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let actB (j : Fin N_B) : Bool :=
      x ⟨(N_A + j.1) * recW, by
        have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let keyBbits (j : Fin N_B) (b : Fin lkey) : Bool :=
      x ⟨(N_A + j.1) * recW + 1 + b.1, by
        have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let valB (j : Fin N_B) (b : Fin v) : Bool :=
      x ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
        have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
    let inRec0 (i : Fin (2 ^ h)) (b : Fin totW) : Bool :=
      matchInRec actA keyAbits valA actB keyBbits valB i b
    let inSortKey (i : Fin (2 ^ h)) : ℕ :=
      matchInSortKey actA keyAbits valA actB keyBbits valB i
    obtain ⟨π0, hπ0⟩ := stable_sort_perm_exists inSortKey
    let outRec0 (r : Fin (2 ^ h)) (b : Fin totW) : Bool := inRec0 (π0 r) b
    let good : MatchVar N_A N_B h totW half → Bool
      | .vFalse => false
      | .vTrue => true
      | .vInA i => !actA i
      | .vInB j => !actB j
      | .vOut r b => outRec0 r b
      | .vActE k => !outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩
      | .vLeN k =>
          if hk : k.1 + 1 < half then
            decide (bitsToNat (fun b : Fin lkey =>
                outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) ≤
              bitsToNat (fun b : Fin lkey =>
                outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩))
          else true
    let okPairs : Prop :=
      (∀ k : Fin half,
        outRec0 (idxO k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ =
          outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩) ∧
      (∀ k : Fin half, outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false →
        outRec0 (idxE k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = false ∧
        outRec0 (idxO k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = true ∧
        (∀ b : Fin lkey,
          outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ =
          outRec0 (idxO k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) ∧
        (∀ b : Fin v,
          outRec0 (idxE k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ =
          outRec0 (idxO k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩)) ∧
      (∀ (k : Fin half) (hk : k.1 + 1 < half),
        outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false →
          outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false ∧
          bitsToNat (fun b : Fin lkey =>
            outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) <
          bitsToNat (fun b : Fin lkey =>
            outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩))
    let matchCond : Prop :=
      (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true →
        bitsToNat (keyAbits i₁) = bitsToNat (keyAbits i₂) → i₁ = i₂) ∧
      (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true →
        bitsToNat (keyBbits j₁) = bitsToNat (keyBbits j₂) → j₁ = j₂) ∧
      (∀ i : Fin N_A, actA i = true →
        ∃ j : Fin N_B, actB j = true ∧
          bitsToNat (keyBbits j) = bitsToNat (keyAbits i) ∧ valB j = valA i) ∧
      (∀ j : Fin N_B, actB j = true →
        ∃ i : Fin N_A, actA i = true ∧
          bitsToNat (keyAbits i) = bitsToNat (keyBbits j) ∧ valA i = valB j)
    -- Step B: `okPairs ↔ matchCond`
    have hOkIff : okPairs ↔ matchCond :=
      matchPairs_spec_iff hh hNAB_le actA keyAbits valA actB keyBbits valB π0 hπ0
    -- Step A: evaluate product for each assignment
    have hprod_eval : ∀ assign : MatchVar N_A N_B h totW half → Bool,
        (∏ m : MatchMod N_A N_B half, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then matchPairsFun x else 0 := by
      intro assign
      have h01 : ∀ m : MatchMod N_A N_B half,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        cases m
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_sort.eval _ = 0 ∨ _; rw [hNsE]; unfold sortFun; dsimp only; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_eqK.eval _ = 0 ∨ _; rw [hEqKE]; split_ifs <;> simp
        · change N_eqV.eval _ = 0 ∨ _; rw [hEqVE]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ _; rw [hLeE]; dsimp only [leFunK]; split_ifs <;> simp
        · dsimp only [net]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff : (∀ m : MatchMod N_A N_B half,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧ okPairs) := by
        constructor
        · intro hall
          have hF : assign .vFalse = false := by
            have h1 := hall .mFalse; dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1; simp only [Sum.elim_inl] at h1
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hT : assign .vTrue = true := by
            have h1 := hall .mTrue; dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1; simp only [Sum.elim_inl] at h1
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hA : ∀ i : Fin N_A, assign (.vInA i) = !actA i := by
            intro i; have h1 := hall (.mNotA i); dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at h1
            dsimp only [actA]
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hB : ∀ j : Fin N_B, assign (.vInB j) = !actB j := by
            intro j; have h1 := hall (.mNotB j); dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1
            simp only [Fin.val_zero, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl, Sum.elim_inr] at h1
            dsimp only [actB]
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hInEq : ∀ (i : Fin (2 ^ h)) (b : Fin totW),
              Sum.elim assign x (inWire i b) = inRec0 i b := by
            intro i b; dsimp only [inWire, inRec0]; unfold matchInRec
            by_cases hiA : i.1 < N_A
            · rw [dif_pos hiA, dif_pos hiA]
              by_cases hb0 : b.1 = 0
              · simp [hb0, hF]
              · rw [dif_neg hb0, dif_neg hb0]
                by_cases hb1 : b.1 ≤ lkey
                · simp [hb1, keyAbits]
                · rw [dif_neg hb1, dif_neg hb1]
                  by_cases hb2 : b.1 = lkey + 1
                  · simp [hb2, hA]
                  · simp [hb2, valA, Kw]
            · rw [dif_neg hiA, dif_neg hiA]
              by_cases hiB : i.1 < N_A + N_B
              · rw [dif_pos hiB, dif_pos hiB]
                by_cases hb0 : b.1 = 0
                · simp [hb0, hT]
                · rw [dif_neg hb0, dif_neg hb0]
                  by_cases hb1 : b.1 ≤ lkey
                  · simp [hb1, keyBbits]
                  · rw [dif_neg hb1, dif_neg hb1]
                    by_cases hb2 : b.1 = lkey + 1
                    · simp [hb2, hB]
                    · simp [hb2, valB, Kw]
              · rw [dif_neg hiB, dif_neg hiB]
                by_cases hb2 : b.1 = lkey + 1
                · simp [hb2, hT]
                · simp [hb2, hF]
          have hOutEq : ∀ r b, assign (.vOut r b) = outRec0 r b := by
            have hS := hall .mSort; change N_sort.eval _ = 1 at hS
            rw [hNsE] at hS; unfold sortFun at hS; dsimp only at hS
            have hex : ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
                (∀ r, (fun b : Fin totW => assign (.vOut r b)) = inRec0 (π r)) ∧
                (∀ i j : Fin (2 ^ h), i < j →
                  inSortKey (π i) < inSortKey (π j) ∨ (inSortKey (π i) = inSortKey (π j) ∧ π i < π j)) := by
              by_contra hno
              have hPneg : ¬ ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
                  (∀ r, (fun b : Fin (Kw + v) => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (r, ⟨Kw + v + b.1, by omega⟩)))) =
                    (fun b : Fin (Kw + v) => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (π r, ⟨b.1, by omega⟩))))) ∧
                  (∀ i j : Fin (2 ^ h), i < j →
                    bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (i, ⟨Kw + v + b.1, by omega⟩)))) <
                    bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (j, ⟨Kw + v + b.1, by omega⟩)))) ∨
                    (bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (i, ⟨Kw + v + b.1, by omega⟩)))) =
                     bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (j, ⟨Kw + v + b.1, by omega⟩)))) ∧ π i < π j)) := by
                rintro ⟨π, hπr, hπk⟩
                have hrow : ∀ r, (fun b : Fin totW => assign (.vOut r b)) = inRec0 (π r) := by
                  intro r; funext b; have hb := congrFun (hπr r) b
                  dsimp only [wire] at hb
                  simp only [Equiv.symm_apply_apply] at hb
                  have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
                  have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
                  simp only [hnot, ↓reduceDIte, b.2, hsub, Sum.elim_inl] at hb
                  rw [hInEq] at hb; exact hb
                apply hno; refine ⟨π, hrow, fun i j hij => ?_⟩
                have hk_eq : ∀ r : Fin (2 ^ h),
                    bitsToNat (fun b : Fin Kw => Sum.elim assign x
                      (wire .mSort (finProdFinEquiv (r, ⟨Kw + v + b.1, by omega⟩)))) =
                    inSortKey (π r) := by
                  intro r; dsimp only [inSortKey]; unfold matchInSortKey; congr 1; funext b
                  dsimp only [wire]; simp only [Equiv.symm_apply_apply]
                  have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
                  have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
                  simp only [hnot, ↓reduceDIte, hsub, Sum.elim_inl]
                  exact congrFun (hrow r) ⟨b.1, by dsimp only [totW, Kw]; omega⟩
                have hkij := hπk i j hij
                rwa [hk_eq i, hk_eq j] at hkij
              rw [if_neg hPneg] at hS; exact zero_ne_one hS
            obtain ⟨π, hπr, hπk⟩ := hex
            have hπeq : π = π0 := stable_sort_perm_unique inSortKey π π0 hπk hπ0
            subst hπeq
            intro r b; exact congrFun (hπr r) b
          have hActE : ∀ k : Fin half,
              assign (.vActE k) = !outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ ∧
              outRec0 (idxO k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ =
                outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ := by
            intro k; have h1 := hall (.mPairFlags k); dsimp only [net, wire] at h1
            rw [singleVertNet_eval] at h1
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inl, Fin.val_one, Nat.one_ne_zero,
              Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hOutEq] at h1
            by_contra hc; rw [if_neg hc] at h1; exact zero_ne_one h1
          have hLeN : ∀ k : Fin half, assign (.vLeN k) = good (.vLeN k) := by
            intro k; have h1 := hall (.mLeNext k); change N_le.eval _ = 1 at h1
            rw [hLeE] at h1; dsimp only [leFunK] at h1
            by_cases hk : k.1 + 1 < half
            · have ha : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]; simp [hk, i.2, hOutEq]
              have hb : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE k) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]
                have hlt1 : ¬ (lkey + i.1 < lkey) := by omega
                have hlt2 : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt1, hlt2, hOutEq]
              have hc : Sum.elim assign x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = assign (.vLeN k) := by
                dsimp only [wire]
                have h1 : ¬ (2 * lkey < lkey) := by omega
                have h2 : ¬ (2 * lkey < 2 * lkey) := by omega
                simp [hk, h1, h2]
              simp only [ha, hb, hc] at h1
              have hres : assign (.vLeN k) = decide (bitsToNat (fun i : Fin lkey =>
                  outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) ≤
                bitsToNat (fun i : Fin lkey =>
                  outRec0 (idxE k) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩)) := by
                by_contra hne; simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
              simpa [good, hk] using hres
            · have ha : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : i.1 < 2 * lkey := by omega
                simp [hk, hlt, hF]
              have hb : (fun i : Fin lkey => Sum.elim assign x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt, hF]
              have hc : Sum.elim assign x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = assign (.vLeN k) := by
                dsimp only [wire]; simp [hk]
              simp only [ha, hb, hc, bitsToNat_zero, le_refl, decide_true] at h1
              have hres : assign (.vLeN k) = true := by
                by_contra hne; simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
              simpa [good, hk] using hres
          have hAssEq : assign = good := by
            funext u; cases u with
            | vFalse => exact hF
            | vTrue => exact hT
            | vInA i => exact hA i
            | vInB j => exact hB j
            | vOut r b => exact hOutEq r b
            | vActE k => exact (hActE k).1
            | vLeN k => exact hLeN k
          refine ⟨hAssEq, fun k => (hActE k).2, ?_, ?_⟩
          · intro k hact0
            have hactE : assign (.vActE k) = true := by rw [(hActE k).1, hact0]; rfl
            have hS := hall (.mPairSides k); dsimp only [net, wire] at hS
            rw [singleVertNet_eval] at hS
            simp only [Fin.val_zero, ↓reduceIte, Sum.elim_inl, Fin.val_one, Nat.one_ne_zero,
              Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hactE, hOutEq] at hS
            have hSide : outRec0 (idxE k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = false ∧
                outRec0 (idxO k) ⟨0, by dsimp only [totW, Kw]; omega⟩ = true := by
              by_contra hc; rw [if_neg (fun h => hc (h trivial))] at hS; exact zero_ne_one hS
            have hK := hall (.mPairEqK k); change N_eqK.eval _ = 1 at hK; rw [hEqKE] at hK
            have hKeq : ∀ b : Fin lkey,
                outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ =
                outRec0 (idxO k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := by
              have h0w : Sum.elim assign x (wire (.mPairEqK k) ⟨0, by dsimp only [arity]; omega⟩) = true := by
                simpa [wire] using hactE
              simp only [h0w] at hK
              by_contra hno; obtain ⟨b, hb⟩ := not_forall.mp hno
              have hneg : ¬ (∀ b : Fin lkey,
                  Sum.elim assign x (wire (.mPairEqK k) ⟨1 + b.1, by dsimp only [arity]; omega⟩) =
                  Sum.elim assign x (wire (.mPairEqK k) ⟨1 + lkey + b.1, by dsimp only [arity]; omega⟩)) := by
                intro hf; have hfb := hf b; dsimp only [wire] at hfb
                have h1 : 1 + b.1 ≠ 0 := by omega
                have h2 : 1 + b.1 < 1 + lkey := by omega
                have h3 : 1 + lkey + b.1 ≠ 0 := by omega
                have h4 : ¬ (1 + lkey + b.1 < 1 + lkey) := by omega
                simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, hOutEq] at hfb
                have h1' : (⟨1 + b.1, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                have h2' : (⟨1 + lkey + b.1 - lkey, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                rw [h1', h2'] at hfb; exact hb hfb
              simp only [hneg, true_imp_iff, ↓reduceIte] at hK; exact zero_ne_one hK
            have hV := hall (.mPairEqV k); change N_eqV.eval _ = 1 at hV; rw [hEqVE] at hV
            have hVeq : ∀ b : Fin v,
                outRec0 (idxE k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ =
                outRec0 (idxO k) ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := by
              have h0w : Sum.elim assign x (wire (.mPairEqV k) ⟨0, by dsimp only [arity]; omega⟩) = true := by
                simpa [wire] using hactE
              simp only [h0w] at hV
              by_contra hno; obtain ⟨b, hb⟩ := not_forall.mp hno
              have hneg : ¬ (∀ b : Fin v,
                  Sum.elim assign x (wire (.mPairEqV k) ⟨1 + b.1, by dsimp only [arity]; omega⟩) =
                  Sum.elim assign x (wire (.mPairEqV k) ⟨1 + v + b.1, by dsimp only [arity]; omega⟩)) := by
                intro hf; have hfb := hf b; dsimp only [wire] at hfb
                have h1 : 1 + b.1 ≠ 0 := by omega
                have h2 : 1 + b.1 < 1 + v := by omega
                have h3 : 1 + v + b.1 ≠ 0 := by omega
                have h4 : ¬ (1 + v + b.1 < 1 + v) := by omega
                simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, hOutEq] at hfb
                have h1' : (⟨Kw + (1 + b.1 - 1), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                have h2' : (⟨Kw + (1 + v + b.1 - 1 - v), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                    ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
                rw [h1', h2'] at hfb; exact hb hfb
              simp only [hneg, true_imp_iff, ↓reduceIte] at hV; exact zero_ne_one hV
            exact ⟨hSide.1, hSide.2, hKeq, hVeq⟩
          · intro k hk hact'
            have hN := hall (.mNextChk k); dsimp only [net, wire] at hN
            rw [singleVertNet_eval] at hN
            simp only [hk, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inl, Fin.val_one,
              Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
              (hActE ⟨k.1 + 1, hk⟩).1, hact', Bool.not_false, (hActE k).1, hLeN k, good] at hN
            have hboth : (!outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩) = true ∧
                decide (bitsToNat (fun b : Fin lkey =>
                    outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩) ≤
                  bitsToNat (fun b : Fin lkey =>
                    outRec0 (idxE k) ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩)) = false := by
              by_contra hc; rw [if_neg (fun h => hc (h trivial))] at hN; exact zero_ne_one hN
            refine ⟨by simpa using hboth.1, ?_⟩
            have hnotle := of_decide_eq_false hboth.2; omega
        · rintro ⟨rfl, hOeq, hPair, hNext⟩ m
          have hInGood : ∀ (i : Fin (2 ^ h)) (b : Fin totW),
              Sum.elim good x (inWire i b) = inRec0 i b := by
            intro i b; dsimp only [inWire, inRec0]; unfold matchInRec
            by_cases hiA : i.1 < N_A
            · rw [dif_pos hiA, dif_pos hiA]
              by_cases hb0 : b.1 = 0
              · simp [hb0, good]
              · rw [dif_neg hb0, dif_neg hb0]
                by_cases hb1 : b.1 ≤ lkey
                · simp [hb1, keyAbits]
                · rw [dif_neg hb1, dif_neg hb1]
                  by_cases hb2 : b.1 = lkey + 1
                  · simp [hb2, good]
                  · simp [hb2, valA, Kw]
            · rw [dif_neg hiA, dif_neg hiA]
              by_cases hiB : i.1 < N_A + N_B
              · rw [dif_pos hiB, dif_pos hiB]
                by_cases hb0 : b.1 = 0
                · simp [hb0, good]
                · rw [dif_neg hb0, dif_neg hb0]
                  by_cases hb1 : b.1 ≤ lkey
                  · simp [hb1, keyBbits]
                  · rw [dif_neg hb1, dif_neg hb1]
                    by_cases hb2 : b.1 = lkey + 1
                    · simp [hb2, good]
                    · simp [hb2, valB, Kw]
              · rw [dif_neg hiB, dif_neg hiB]
                by_cases hb2 : b.1 = lkey + 1
                · simp [hb2, good]
                · simp [hb2, good]
          cases m with
          | mFalse => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mTrue => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mNotA i => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mNotB j => dsimp only [net, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          | mSort =>
            change N_sort.eval _ = 1; rw [hNsE]; unfold sortFun; dsimp only
            refine if_pos ⟨π0, ?_, ?_⟩
            · intro r; funext b; dsimp only [wire]
              simp only [Equiv.symm_apply_apply]
              have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
              have hb : b.1 < totW := b.2
              have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
              simp only [hnot, ↓reduceDIte, hb, hsub, Sum.elim_inl, good]
              exact (hInGood (π0 r) ⟨b.1, hb⟩).symm
            · intro i j hij
              have hk_eq : ∀ r : Fin (2 ^ h),
                  bitsToNat (fun b : Fin Kw => Sum.elim good x
                    (wire .mSort (finProdFinEquiv (r, ⟨Kw + v + b.1, by omega⟩)))) = inSortKey (π0 r) := by
                intro r; dsimp only [inSortKey]; unfold matchInSortKey; congr 1; funext b; dsimp only [wire]
                simp only [Equiv.symm_apply_apply]
                have hnot : ¬ (Kw + v + b.1 < totW) := by dsimp only [totW]; omega
                have hsub : Kw + v + b.1 - totW = b.1 := by dsimp only [totW]; omega
                simp [hnot, hsub, good, outRec0, inRec0]
              simp only [hk_eq i, hk_eq j]; exact hπ0 i j hij
          | mPairFlags k =>
            dsimp only [net, wire]; rw [singleVertNet_eval]
            exact if_pos ⟨rfl, hOeq k⟩
          | mPairSides k =>
            dsimp only [net, wire]; rw [singleVertNet_eval]
            refine if_pos fun hact => ?_
            have hact0 : outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
              dsimp only [good] at hact; simpa using hact
            exact ⟨(hPair k hact0).1, (hPair k hact0).2.1⟩
          | mPairEqK k =>
            change N_eqK.eval _ = 1; rw [hEqKE]
            refine if_pos fun hact b => ?_
            have hact0 : outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
              dsimp only [wire, good] at hact; simpa using hact
            dsimp only [wire]
            have h1 : 1 + b.1 ≠ 0 := by omega
            have h2 : 1 + b.1 < 1 + lkey := by omega
            have h3 : 1 + lkey + b.1 ≠ 0 := by omega
            have h4 : ¬ (1 + lkey + b.1 < 1 + lkey) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, good]
            have h1' : (⟨1 + b.1, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            have h2' : (⟨1 + lkey + b.1 - lkey, by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨b.1 + 1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1', h2']; exact (hPair k hact0).2.2.1 b
          | mPairEqV k =>
            change N_eqV.eval _ = 1; rw [hEqVE]
            refine if_pos fun hact b => ?_
            have hact0 : outRec0 (idxE k) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
              dsimp only [wire, good] at hact; simpa using hact
            dsimp only [wire]
            have h1 : 1 + b.1 ≠ 0 := by omega
            have h2 : 1 + b.1 < 1 + v := by omega
            have h3 : 1 + v + b.1 ≠ 0 := by omega
            have h4 : ¬ (1 + v + b.1 < 1 + v) := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte, Sum.elim_inl, good]
            have h1' : (⟨Kw + (1 + b.1 - 1), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            have h2' : (⟨Kw + (1 + v + b.1 - 1 - v), by dsimp only [totW, Kw]; omega⟩ : Fin totW) =
                ⟨Kw + b.1, by dsimp only [totW, Kw]; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [h1', h2']; exact (hPair k hact0).2.2.2 b
          | mLeNext k =>
            change N_le.eval _ = 1; rw [hLeE]; dsimp only [leFunK]
            by_cases hk : k.1 + 1 < half
            · refine if_pos ?_
              have ha : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]; simp [hk, i.2, good]
              have hb : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun i : Fin lkey => outRec0 (idxE k) ⟨i.1 + 1, by dsimp only [totW, Kw]; omega⟩) := by
                funext i; dsimp only [wire]
                have hlt1 : ¬ (lkey + i.1 < lkey) := by omega
                have hlt2 : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt1, hlt2, good]
              have hc : Sum.elim good x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = good (.vLeN k) := by
                dsimp only [wire]
                have h1 : ¬ (2 * lkey < lkey) := by omega
                have h2 : ¬ (2 * lkey < 2 * lkey) := by omega
                simp [hk, h1, h2]
              simp only [ha, hb, hc, good, hk, ↓reduceDIte]
            · refine if_pos ?_
              have ha : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : i.1 < 2 * lkey := by omega
                simp [hk, hlt, good]
              have hb : (fun i : Fin lkey => Sum.elim good x (wire (.mLeNext k) ⟨lkey + i.1, by dsimp only [arity]; omega⟩)) =
                  (fun _ => false) := by
                funext i; dsimp only [wire]
                have hlt : lkey + i.1 < 2 * lkey := by omega
                simp [hk, hlt, good]
              have hc : Sum.elim good x (wire (.mLeNext k) ⟨2 * lkey, by dsimp only [arity]; omega⟩) = good (.vLeN k) := by
                dsimp only [wire]; simp [hk]
              simp only [ha, hb, hc, bitsToNat_zero, le_refl, decide_true, good, hk, ↓reduceDIte]
          | mNextChk k =>
            dsimp only [net, wire]; rw [singleVertNet_eval]
            by_cases hk : k.1 + 1 < half
            · refine if_pos fun hact' => ?_
              have hact0 : outRec0 (idxE ⟨k.1 + 1, hk⟩) ⟨lkey + 1, by dsimp only [totW, Kw]; omega⟩ = false := by
                simp only [hk, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inl, good] at hact'
                simpa using hact'
              obtain ⟨hprev, hlt⟩ := hNext k hk hact0
              simp only [hk, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inl,
                Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, good, hprev, Bool.not_false,
                true_and]
              exact decide_eq_false (by omega)
            · refine if_pos fun hc => ?_
              simp [hk, good] at hc
      by_cases hg : assign = good
      · rw [if_pos hg]
        dsimp only [matchPairsFun]
        by_cases hmc : matchCond
        · rw [if_pos (hAllIff.mpr ⟨hg, hOkIff.mpr hmc⟩), if_pos hmc]
        · rw [if_neg (fun h => hmc (hOkIff.mp (hAllIff.mp h).2)), if_neg hmc]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    simp_rw [hprod_eval]
    exact sum_ite_eq_val good (matchPairsFun x)
  -- Volume bound
  have hS_nat : netVol K matchPairsFun ≤
      (∑ m : MatchMod N_A N_B half, 3 * (net m).size) +
      Fintype.card (MatchVar N_A N_B h totW half) + (N_A + N_B) * recW :=
    le_trans (netVol_le_of_exists N hNt hEq) hNsz
  have hModSum : (∑ m : MatchMod N_A N_B half, 3 * (net m).size) ≤
      3 * netVol K (sortFun K h Kw v) + 3 * half * netVol K leFunK +
      9 * (N_A + N_B) + half * (45 * (lkey + 1) + 45 * (v + 1) + 36) + 12 := by
    rw [Fintype.sum_equiv (matchModEquiv N_A N_B half)
      (fun m => 3 * (net m).size)
      (fun y => 3 * (net ((matchModEquiv N_A N_B half).symm y)).size)
      (fun m => by cases m <;> rfl)]
    rw [Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
    have sF : (∑ _u : Unit, 3 * (net .mFalse).size) = 6 := by
      rw [Fintype.sum_unique]; rfl
    have sT : (∑ _u : Unit, 3 * (net .mTrue).size) = 6 := by
      rw [Fintype.sum_unique]; rfl
    have sA : (∑ i : Fin N_A, 3 * (net (.mNotA i)).size) = 9 * N_A := by
      have : ∀ i : Fin N_A, 3 * (net (.mNotA i)).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sB : (∑ j : Fin N_B, 3 * (net (.mNotB j)).size) = 9 * N_B := by
      have : ∀ j : Fin N_B, 3 * (net (.mNotB j)).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sS : (∑ _u : Unit, 3 * (net .mSort).size) = 3 * netVol K (sortFun K h Kw v) := by
      rw [Fintype.sum_unique]; exact congrArg (3 * ·) hNsSz
    have sPF : (∑ k : Fin half, 3 * (net (.mPairFlags k)).size) = 12 * half := by
      have : ∀ k : Fin half, 3 * (net (.mPairFlags k)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sPS : (∑ k : Fin half, 3 * (net (.mPairSides k)).size) = 12 * half := by
      have : ∀ k : Fin half, 3 * (net (.mPairSides k)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have sPK : (∑ k : Fin half, 3 * (net (.mPairEqK k)).size) ≤ half * (45 * (lkey + 1)) := by
      calc (∑ _k : Fin half, 3 * N_eqK.size) = half * (3 * N_eqK.size) := by simp
        _ ≤ half * (45 * (lkey + 1)) := Nat.mul_le_mul_left half (by omega)
    have sPV : (∑ k : Fin half, 3 * (net (.mPairEqV k)).size) ≤ half * (45 * (v + 1)) := by
      calc (∑ _k : Fin half, 3 * N_eqV.size) = half * (3 * N_eqV.size) := by simp
        _ ≤ half * (45 * (v + 1)) := Nat.mul_le_mul_left half (by omega)
    have sLN : (∑ k : Fin half, 3 * (net (.mLeNext k)).size) = 3 * half * netVol K leFunK := by
      change (∑ _k : Fin half, 3 * N_le.size) = _; rw [hLeSz]; simp; ring
    have sNC : (∑ k : Fin half, 3 * (net (.mNextChk k)).size) = 12 * half := by
      have : ∀ k : Fin half, 3 * (net (.mNextChk k)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    dsimp only [matchModEquiv, Equiv.symm_apply_apply]
    change ((∑ _u : Unit, 3 * (net .mFalse).size) +
      ((∑ _u : Unit, 3 * (net .mTrue).size) +
      ((∑ i : Fin N_A, 3 * (net (.mNotA i)).size) +
      ((∑ j : Fin N_B, 3 * (net (.mNotB j)).size) +
       (∑ _u : Unit, 3 * (net .mSort).size))))) +
      ((∑ k : Fin half, 3 * (net (.mPairFlags k)).size) +
      ((∑ k : Fin half, 3 * (net (.mPairSides k)).size) +
      ((∑ k : Fin half, 3 * (net (.mPairEqK k)).size) +
      ((∑ k : Fin half, 3 * (net (.mPairEqV k)).size) +
      ((∑ k : Fin half, 3 * (net (.mLeNext k)).size) +
       (∑ k : Fin half, 3 * (net (.mNextChk k)).size)))))) ≤ _
    rw [sF, sT, sA, sB, sS, sPF, sPS, sLN, sNC]
    have hadd : 12 * half + 12 * half + 12 * half = half * 36 := by ring
    linarith
  have hCardInt : Fintype.card (MatchVar N_A N_B h totW half) =
      2 + N_A + N_B + 2 ^ h * totW + 2 * half := by
    rw [Fintype.card_congr (matchVarEquiv N_A N_B h totW half)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
    omega
  have hTotNat : netVol K matchPairsFun ≤
      3 * netVol K (sortFun K h Kw v) + 3 * half * netVol K leFunK +
      2 ^ h * (100 * (c * h)) := by
    have hrec_le : recW ≤ c * h := by dsimp only [recW]; omega
    have htotW_le : totW ≤ c * h := by dsimp only [totW, Kw]; omega
    have hch_ge : 2 ≤ c * h := by omega
    have h2h_ge : 2 ≤ 2 ^ h := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh
    have hlv1 : 45 * (lkey + 1) + 45 * (v + 1) + 36 ≤ 126 * (c * h) := by omega
    have hhalf_le : half * (45 * (lkey + 1) + 45 * (v + 1) + 36) ≤ 63 * 2 ^ h * (c * h) := by
      calc half * (45 * (lkey + 1) + 45 * (v + 1) + 36) ≤ half * (126 * (c * h)) :=
            Nat.mul_le_mul_left half hlv1
        _ = 63 * (2 * half) * (c * h) := by ring
        _ = 63 * 2 ^ h * (c * h) := by rw [htwo_half]
    have hNAB_rec : (N_A + N_B) * recW ≤ 2 ^ h * (c * h) := Nat.mul_le_mul hNAB_le hrec_le
    have h2h_tot : 2 ^ h * totW ≤ 2 ^ h * (c * h) := Nat.mul_le_mul_left _ htotW_le
    have hsmall : 10 * (N_A + N_B) + 2 * half + 14 ≤ 30 * 2 ^ h * (c * h) := by
      have h1 : 10 * (N_A + N_B) + 2 * half + 14 ≤ 30 * 2 ^ h := by omega
      calc 10 * (N_A + N_B) + 2 * half + 14 ≤ 30 * 2 ^ h := h1
        _ = 30 * 2 ^ h * 1 := (Nat.mul_one _).symm
        _ ≤ 30 * 2 ^ h * (c * h) := Nat.mul_le_mul_left _ (by omega)
    calc netVol K matchPairsFun
        ≤ (∑ m : MatchMod N_A N_B half, 3 * (net m).size) +
          Fintype.card (MatchVar N_A N_B h totW half) + (N_A + N_B) * recW := hS_nat
      _ ≤ 3 * netVol K (sortFun K h Kw v) + 3 * half * netVol K leFunK +
          (half * (45 * (lkey + 1) + 45 * (v + 1) + 36) + 2 ^ h * totW + (N_A + N_B) * recW +
           (10 * (N_A + N_B) + 2 * half + 14)) := by rw [hCardInt]; omega
      _ ≤ 3 * netVol K (sortFun K h Kw v) + 3 * half * netVol K leFunK + 2 ^ h * (100 * (c * h)) := by
          have h100 : 63 * 2 ^ h * (c * h) + 2 ^ h * (c * h) + 2 ^ h * (c * h) + 30 * 2 ^ h * (c * h) ≤
              2 ^ h * (100 * (c * h)) := by
            have : 63 * 2 ^ h * (c * h) + 2 ^ h * (c * h) + 2 ^ h * (c * h) + 30 * 2 ^ h * (c * h) =
                2 ^ h * (95 * (c * h)) := by ring
            rw [this]; exact Nat.mul_le_mul_left _ (by omega)
          omega
  have hreal : (netVol K matchPairsFun : ℝ) ≤
      3 * (netVol K (sortFun K h Kw v) : ℝ) +
      3 * (half : ℝ) * (netVol K leFunK : ℝ) +
      100 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
    have : ((2 ^ h * (100 * (c * h)) : ℕ) : ℝ) = 100 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
      push_cast; ring
    rw [← this]; exact_mod_cast hTotNat
  have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have h1_le_hκ : (1 : ℝ) ≤ (h : ℝ) ^ κ := Real.one_le_rpow h1_le_h (le_of_lt hκ)
  have hh_le_h1κ : (h : ℝ) ≤ (h : ℝ) ^ (1 + κ) := by
    rw [Real.rpow_add hh_pos, Real.rpow_one]
    simpa [mul_one] using mul_le_mul_of_nonneg_left h1_le_hκ (le_of_lt hh_pos)
  have ht1 : 3 * (netVol K (sortFun K h Kw v) : ℝ) ≤ 3 * C_s * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have := hSort h Kw v hh hKwv; linarith
  have ht2 : 3 * (half : ℝ) * (netVol K leFunK : ℝ) ≤
      200 * (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have hle1 : (netVol K leFunK : ℝ) ≤ C_arith * ((lkey + 1 : ℕ) : ℝ) := hLe lkey
    have hl1 : ((lkey + 1 : ℕ) : ℝ) ≤ (c : ℝ) * (h : ℝ) := by
      have : lkey + 1 ≤ c * h := by omega
      exact_mod_cast this
    have hhalfR : (half : ℝ) ≤ (2 ^ h : ℝ) := by
      have : half ≤ 2 ^ h := by omega
      exact_mod_cast this
    have h1 : (netVol K leFunK : ℝ) ≤ C_arith * ((c : ℝ) * (h : ℝ)) :=
      le_trans hle1 (mul_le_mul_of_nonneg_left hl1 (by positivity))
    have h0a : 3 * (half : ℝ) * (netVol K leFunK : ℝ) ≤ 3 * (half : ℝ) * (C_arith * ((c : ℝ) * (h : ℝ))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h0b : 3 * (half : ℝ) * (C_arith * ((c : ℝ) * (h : ℝ))) ≤
        3 * (2 ^ h : ℝ) * (C_arith * ((c : ℝ) * (h : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hhalfR (by positivity : (0 : ℝ) ≤ 3 * (C_arith * ((c : ℝ) * (h : ℝ))))
      linarith
    have h0c := mul_le_mul_of_nonneg_left hh_le_h1κ (by positivity : (0 : ℝ) ≤ 3 * (c : ℝ) * C_arith * (2 ^ h : ℝ))
    have h0d : (0 : ℝ) ≤ (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
    linarith
  have ht3 : 100 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ≤
      200 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have h0a := mul_le_mul_of_nonneg_left hh_le_h1κ (by positivity : (0 : ℝ) ≤ 100 * (c : ℝ) * (2 ^ h : ℝ))
    have h0b : (0 : ℝ) ≤ (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
    linarith
  linarith

/-! ## Section 5: Part 3 (`twoLevelFirstGoodFun`) -/

private lemma twoLevelFirstGoodFun_bound {K : Type} [Field K] (C_arith : ℕ) (hCa : 1 ≤ C_arith)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (hSum : ∀ P B : ℕ,
      let sumTreeFun : (Fin ((P + 1) * B) → Bool) → K := fun x =>
        let a (i : Fin P) : Fin B → Bool := fun b =>
          x ⟨i.1 * B + b.1, by
            have h1 : (i.1 + 1) * B ≤ (P + 1) * B := Nat.mul_le_mul_right B (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega⟩
        let tot : Fin B → Bool := fun b => x ⟨P * B + b.1, by rw [Nat.add_mul, one_mul]; omega⟩
        if (∑ i : Fin P, bitsToNat (a i)) = bitsToNat tot then 1 else 0
      netVol K sumTreeFun ≤ C_arith * (P + 1) * (B + 1))
    (hFG : ∀ C_cand L_c : ℕ,
      let firstGoodFun : (Fin (C_cand + L_c) → Bool) → K := fun x =>
        let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
        let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
        if hlt : idx < C_cand then
          if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1 else 0
        else 0
      netVol K firstGoodFun ≤ C_arith * (C_cand + 1) * (L_c + 1))
    (H G_blk C_cand B_leaf B_blk B_glob L_c : ℕ)
    (hLB : B_leaf ≤ B_blk) (hBG : B_blk ≤ B_glob)
    (hOv1 : G_blk * (2 ^ B_leaf - 1) < 2 ^ B_blk)
    (hOv2 : H * (G_blk * (2 ^ B_leaf - 1)) < 2 ^ B_glob) :
    let totIn : ℕ := C_cand * H * G_blk * B_leaf + B_glob + L_c
    let twoLevelFirstGoodFun : (Fin totIn → Bool) → K := fun input =>
      let contrib (c : Fin C_cand) (v : Fin H) (g : Fin G_blk) : ℕ :=
        bitsToNat fun b : Fin B_leaf =>
          input ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
            have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
              have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
              rw [Nat.add_mul, one_mul] at this; omega
            have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
              have := Nat.mul_le_mul_right G_blk h1
              rw [Nat.add_mul, one_mul] at this; omega
            have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
            rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
      let bound : ℕ :=
        bitsToNat fun b : Fin B_glob =>
          input ⟨C_cand * H * G_blk * B_leaf + b.1, by dsimp only [totIn]; omega⟩
      let idx : ℕ :=
        bitsToNat fun b : Fin L_c =>
          input ⟨C_cand * H * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩
      let isGood (c : Fin C_cand) : Prop :=
        (∑ v : Fin H, ∑ g : Fin G_blk, contrib c v g) ≤ bound
      if hlt : idx < C_cand then
        if isGood ⟨idx, hlt⟩ ∧ ∀ c' : Fin C_cand, c'.1 < idx → ¬ isGood c' then 1 else 0
      else 0
    netVol K twoLevelFirstGoodFun ≤
      (20 * C_arith + 20) * (C_cand * (H * G_blk * (B_blk + 1) + H * (B_glob + 1)) +
        (C_cand + 1) * (L_c + 1) + B_glob + 1) := by
  intro totIn twoLevelFirstGoodFun
  -- Handle `H = 0` separately so `C_cand * (B_glob + 1) ≤ C_cand * H * (B_glob + 1)` holds in the main case!
  by_cases hH0 : H = 0
  · subst hH0
    by_cases hC0 : C_cand = 0
    · subst hC0
      -- `twoLevelFirstGoodFun` is identically `0`
      obtain ⟨N, hT, hE, hS⟩ :=
        compileTrivModNet Empty Unit (fun _ => 0)
          (fun _ => singleVertNet 0 (fun _ => (0 : K)))
          (fun _ => singleVertNet_isTrivalent (by omega) _)
          (fun _ q => Fin.elim0 q)
      have hEq : N.eval = twoLevelFirstGoodFun := by
        funext x; rw [hE x, Fintype.sum_unique, Fintype.prod_unique]
        rw [singleVertNet_eval]; dsimp only [twoLevelFirstGoodFun]; simp
      calc netVol K twoLevelFirstGoodFun ≤ N.size := netVol_le_of_exists N hT hEq
        _ ≤ (∑ _u : Unit, 3 * (singleVertNet 0 (fun _ => (0 : K))).size) + 0 + totIn := hS
        _ = 3 + totIn := by rw [Fintype.sum_unique, singleVertNet_size]
        _ ≤ (20 * C_arith + 20) * (0 * (0 * G_blk * (B_blk + 1) + 0 * (B_glob + 1)) +
              (0 + 1) * (L_c + 1) + B_glob + 1) := by
            dsimp only [totIn]; simp only [Nat.zero_mul, zero_add]; nlinarith
    · -- `H = 0` and `C_cand ≥ 1`: every `c` has sum `0 ≤ bound`, so `twoLevelFirstGoodFun x = if idx = 0 then 1 else 0`
      let net : Fin L_c → TensorNet K 1 := fun _ =>
        singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
      let wire : ∀ b : Fin L_c, Fin 1 → Empty ⊕ Fin totIn := fun b _ =>
        Sum.inr ⟨C_cand * 0 * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩
      obtain ⟨N, hT, hE, hS⟩ :=
        compileTrivModNet Empty (Fin L_c) (fun _ => 1) net
          (fun _ => singleVertNet_isTrivalent (by omega) _) wire
      have hEq : N.eval = twoLevelFirstGoodFun := by
        funext x; rw [hE x, Fintype.sum_unique]
        have hf : ∀ (a : Empty → Bool) (b : Fin L_c),
            (net b).eval (fun p => Sum.elim a x (wire b p)) =
            if x ⟨C_cand * 0 * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩ = false
            then 1 else 0 := fun _ _ => singleVertNet_eval 1 _ _
        simp_rw [hf]
        dsimp only [twoLevelFirstGoodFun]
        set idx := bitsToNat (fun b : Fin L_c =>
          x ⟨C_cand * 0 * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩)
        have hidx0 : idx = 0 ↔ ∀ b : Fin L_c,
            x ⟨C_cand * 0 * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩ = false :=
          bitsToNat_eq_zero_iff _
        by_cases h0 : idx = 0
        · have hall := hidx0.mp h0
          rw [Finset.prod_eq_one fun b _ => if_pos (hall b)]
          have hlt : idx < C_cand := by omega
          rw [dif_pos hlt, if_pos]
          refine ⟨by simp, fun c' hc' => by omega⟩
        · have hex : ∃ b : Fin L_c,
              x ⟨C_cand * 0 * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩ ≠ false :=
            not_forall.mp (mt hidx0.mpr h0)
          obtain ⟨b, hb⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)]
          by_cases hlt : idx < C_cand
          · rw [dif_pos hlt, if_neg]
            rintro ⟨_, hmin⟩
            exact hmin ⟨0, Nat.pos_of_ne_zero hC0⟩ (by show 0 < idx; omega) (by simp)
          · rw [dif_neg hlt]
      have hMod : (∑ b : Fin L_c, 3 * (net b).size) = 6 * L_c := by
        have : ∀ b : Fin L_c, 3 * (net b).size = 6 := fun _ => by
          dsimp only [net]; rw [singleVertNet_size]
        simp_rw [this]; simp [Nat.mul_comm]
      calc netVol K twoLevelFirstGoodFun ≤ N.size := netVol_le_of_exists N hT hEq
        _ ≤ 6 * L_c + 0 + totIn := by rw [← hMod]; exact hS
        _ ≤ (20 * C_arith + 20) * (C_cand * (0 * G_blk * (B_blk + 1) + 0 * (B_glob + 1)) +
              (C_cand + 1) * (L_c + 1) + B_glob + 1) := by
            dsimp only [totIn]; simp only [Nat.mul_zero, Nat.zero_mul, zero_add]
            have hCL : L_c ≤ (C_cand + 1) * (L_c + 1) := by nlinarith
            nlinarith
  have hHpos : 1 ≤ H := Nat.pos_of_ne_zero hH0
  let sumG : (Fin ((G_blk + 1) * B_blk) → Bool) → K := fun x =>
    let a (i : Fin G_blk) : Fin B_blk → Bool := fun b =>
      x ⟨i.1 * B_blk + b.1, by
        have h1 : (i.1 + 1) * B_blk ≤ (G_blk + 1) * B_blk := Nat.mul_le_mul_right B_blk (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    let tot : Fin B_blk → Bool := fun b => x ⟨G_blk * B_blk + b.1, by rw [Nat.add_mul, one_mul]; omega⟩
    if (∑ i : Fin G_blk, bitsToNat (a i)) = bitsToNat tot then 1 else 0
  let sumH : (Fin ((H + 1) * B_glob) → Bool) → K := fun x =>
    let a (i : Fin H) : Fin B_glob → Bool := fun b =>
      x ⟨i.1 * B_glob + b.1, by
        have h1 : (i.1 + 1) * B_glob ≤ (H + 1) * B_glob := Nat.mul_le_mul_right B_glob (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega⟩
    let tot : Fin B_glob → Bool := fun b => x ⟨H * B_glob + b.1, by rw [Nat.add_mul, one_mul]; omega⟩
    if (∑ i : Fin H, bitsToNat (a i)) = bitsToNat tot then 1 else 0
  let leG : (Fin (2 * B_glob + 1) → Bool) → K := fun x =>
    if x ⟨2 * B_glob, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_glob => x ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_glob => x ⟨B_glob + i.1, by omega⟩))
    then 1 else 0
  let fgF : (Fin (C_cand + L_c) → Bool) → K := fun x =>
    let good (j : Fin C_cand) : Bool := x ⟨j.1, by omega⟩
    let idx : ℕ := bitsToNat (fun b : Fin L_c => x ⟨C_cand + b.1, by omega⟩)
    if hlt : idx < C_cand then
      if good ⟨idx, hlt⟩ = true ∧ ∀ j : Fin C_cand, j.1 < idx → good j = false then 1 else 0
    else 0
  obtain ⟨N_sumG, hGT, hGE, hGSz⟩ := netVol_exists_optimal sumG
  obtain ⟨N_sumH, hHT, hHE, hHSz⟩ := netVol_exists_optimal sumH
  obtain ⟨N_leG, hLT, hLE, hLSz⟩ := netVol_exists_optimal leG
  obtain ⟨N_fg, hFGT, hFGE, hFGSz⟩ := netVol_exists_optimal fgF
  let IntVar := Unit ⊕ (Fin C_cand × Fin H × Fin B_blk) ⊕ (Fin C_cand × Fin B_glob) ⊕ Fin C_cand
  let vZero : IntVar := Sum.inl ()
  let vHost (c : Fin C_cand) (v : Fin H) (b : Fin B_blk) : IntVar := Sum.inr (Sum.inl (c, v, b))
  let vGlob (c : Fin C_cand) (b : Fin B_glob) : IntVar := Sum.inr (Sum.inr (Sum.inl (c, b)))
  let vGood (c : Fin C_cand) : IntVar := Sum.inr (Sum.inr (Sum.inr c))
  let Mod := Unit ⊕ (Fin C_cand × Fin H) ⊕ Fin C_cand ⊕ Fin C_cand ⊕ Unit
  let arity : Mod → ℕ :=
    Sum.elim (fun _ => 1) <|
    Sum.elim (fun _ => (G_blk + 1) * B_blk) <|
    Sum.elim (fun _ => (H + 1) * B_glob) <|
    Sum.elim (fun _ => 2 * B_glob + 1) <|
    (fun _ => C_cand + L_c)
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl _) => N_sumG
    | Sum.inr (Sum.inr (Sum.inl _)) => N_sumH
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl _))) => N_leG
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => N_fg
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin totIn := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl vZero
    | Sum.inr (Sum.inl (c, v)) => fun p =>
        if hB0 : B_blk = 0 then Sum.inl vZero
        else
          let g := p.1 / B_blk
          let b := p.1 % B_blk
          if hg : g < G_blk then
            if hb : b < B_leaf then
              Sum.inr ⟨((c.1 * H + v.1) * G_blk + g) * B_leaf + b, by
                have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                  have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                  rw [Nat.add_mul, one_mul] at this; omega
                have h2 : (c.1 * H + v.1) * G_blk + g + 1 ≤ C_cand * H * G_blk := by
                  have := Nat.mul_le_mul_right G_blk h1
                  rw [Nat.add_mul, one_mul] at this; omega
                have h3 : (((c.1 * H + v.1) * G_blk + g) + 1) * B_leaf ≤
                    C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
            else Sum.inl vZero
          else
            Sum.inl (vHost c v ⟨b, Nat.mod_lt _ (by omega)⟩)
    | Sum.inr (Sum.inr (Sum.inl c)) => fun p =>
        if hB0 : B_glob = 0 then Sum.inl vZero
        else
          let v := p.1 / B_glob
          let b := p.1 % B_glob
          if hv : v < H then
            if hb : b < B_blk then Sum.inl (vHost c ⟨v, hv⟩ ⟨b, hb⟩)
            else Sum.inl vZero
          else
            Sum.inl (vGlob c ⟨b, Nat.mod_lt _ (by omega)⟩)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl c))) => fun p =>
        if hp1 : p.1 < B_glob then Sum.inl (vGlob c ⟨p.1, hp1⟩)
        else if hp2 : p.1 < 2 * B_glob then
          Sum.inr ⟨C_cand * H * G_blk * B_leaf + (p.1 - B_glob), by dsimp only [totIn]; omega⟩
        else Sum.inl (vGood c)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => fun p =>
        if hp : p.1 < C_cand then Sum.inl (vGood ⟨p.1, hp⟩)
        else Sum.inr ⟨C_cand * H * G_blk * B_leaf + B_glob + (p.1 - C_cand), by
          have hp_lt : p.1 < C_cand + L_c := p.2; dsimp only [totIn]; omega⟩
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | ⟨c, v⟩ | c | c | ⟨⟩
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · exact hGT
    · exact hHT
    · exact hLT
    · exact hFGT
  obtain ⟨N, hNt, hNe, hNsz⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  have hEq : N.eval = twoLevelFirstGoodFun := by
    funext x; rw [hNe x]
    let contrib (c : Fin C_cand) (v : Fin H) (g : Fin G_blk) : ℕ :=
      bitsToNat fun b : Fin B_leaf =>
        x ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
          have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
            have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
            rw [Nat.add_mul, one_mul] at this; omega
          have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
            have := Nat.mul_le_mul_right G_blk h1
            rw [Nat.add_mul, one_mul] at this; omega
          have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
              C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
          rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
    let hostVal (c : Fin C_cand) (v : Fin H) : ℕ := ∑ g : Fin G_blk, contrib c v g
    let globVal (c : Fin C_cand) : ℕ := ∑ v : Fin H, hostVal c v
    let bound : ℕ := bitsToNat fun b : Fin B_glob =>
      x ⟨C_cand * H * G_blk * B_leaf + b.1, by dsimp only [totIn]; omega⟩
    have hHostLt : ∀ c v, hostVal c v < 2 ^ B_blk := by
      intro c v
      calc hostVal c v ≤ ∑ _g : Fin G_blk, (2 ^ B_leaf - 1) :=
            Finset.sum_le_sum fun g _ => Nat.le_pred_of_lt (bitsToNat_lt _)
        _ = G_blk * (2 ^ B_leaf - 1) := by simp
        _ < 2 ^ B_blk := hOv1
    have hGlobLt : ∀ c, globVal c < 2 ^ B_glob := by
      intro c
      have h1 : ∀ v : Fin H, hostVal c v ≤ G_blk * (2 ^ B_leaf - 1) := fun v => by
        calc hostVal c v ≤ ∑ _g : Fin G_blk, (2 ^ B_leaf - 1) :=
              Finset.sum_le_sum fun g _ => Nat.le_pred_of_lt (bitsToNat_lt _)
          _ = G_blk * (2 ^ B_leaf - 1) := by simp
      calc globVal c ≤ ∑ _v : Fin H, (G_blk * (2 ^ B_leaf - 1)) := Finset.sum_le_sum fun v _ => h1 v
        _ = H * (G_blk * (2 ^ B_leaf - 1)) := by simp
        _ < 2 ^ B_glob := hOv2
    let good : IntVar → Bool := fun u =>
      match u with
      | Sum.inl () => false
      | Sum.inr (Sum.inl (c, v, b)) => Nat.testBit (hostVal c v) b.1
      | Sum.inr (Sum.inr (Sum.inl (c, b))) => Nat.testBit (globVal c) b.1
      | Sum.inr (Sum.inr (Sum.inr c)) => decide (globVal c ≤ bound)
    have hZExt : ∀ {B₁ B₂ : ℕ} (hle : B₁ ≤ B₂) (f : Fin B₁ → Bool),
        bitsToNat (fun b : Fin B₂ => if hb : b.1 < B₁ then f ⟨b.1, hb⟩ else false) =
        bitsToNat f := by
      intro B₁ B₂ hle f
      unfold bitsToNat
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : Fin B₂ => b.1 < B₁)]
      have hhi : (∑ b ∈ Finset.univ.filter (fun b : Fin B₂ => ¬ b.1 < B₁),
          if (if hb : b.1 < B₁ then f ⟨b.1, hb⟩ else false) then 2 ^ b.1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun b hb => ?_
        have hnot : ¬ b.1 < B₁ := (Finset.mem_filter.mp hb).2
        simp [hnot]
      rw [hhi, add_zero]
      refine Finset.sum_bij (fun b hb => ⟨b.1, (Finset.mem_filter.mp hb).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; exact this)
      · intro a _; exact ⟨⟨a.1, lt_of_lt_of_le a.2 hle⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩
      · intro b hb; simp [(Finset.mem_filter.mp hb).2]
    have hterm : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then twoLevelFirstGoodFun x else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | ⟨c, v⟩ | c | c | ⟨⟩
        · dsimp only [arity, net, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_sumG.eval _ = 0 ∨ N_sumG.eval _ = 1; rw [hGE]; dsimp only [sumG]; split_ifs <;> simp
        · change N_sumH.eval _ = 0 ∨ N_sumH.eval _ = 1; rw [hHE]; dsimp only [sumH]; split_ifs <;> simp
        · change N_leG.eval _ = 0 ∨ N_leG.eval _ = 1; rw [hLE]; dsimp only [leG]; split_ifs <;> simp
        · change N_fg.eval _ = 0 ∨ N_fg.eval _ = 1; rw [hFGE]; dsimp only [fgF]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hNonFG : (∀ m : Mod, m ≠ Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) →
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔ assign = good := by
        constructor
        · intro hall
          have hZ : assign vZero = false := by
            have h1 := hall (Sum.inl ()) (by intro h; cases h)
            dsimp only [arity, net, Sum.elim, wire] at h1; rw [singleVertNet_eval] at h1
            simp only [Sum.elim_inl] at h1
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hHostEq : ∀ c v,
              (fun b : Fin B_blk => assign (vHost c v b)) =
              (fun b : Fin B_blk => Nat.testBit (hostVal c v) b.1) := by
            intro c v
            let f : Fin ((G_blk + 1) * B_blk) → Bool :=
              fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl (c, v))) p)
            have hM : N_sumG.eval f = 1 := hall (Sum.inr (Sum.inl (c, v))) (by intro h; cases h)
            rw [hGE] at hM; dsimp only [sumG] at hM
            have hsum_eq : (∑ g : Fin G_blk, bitsToNat fun b : Fin B_blk =>
                f ⟨g.1 * B_blk + b.1, by
                  have h1 : (g.1 + 1) * B_blk ≤ (G_blk + 1) * B_blk := Nat.mul_le_mul_right B_blk (by omega)
                  rw [Nat.add_mul, one_mul] at h1; omega⟩) = hostVal c v := by
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hB0 : B_blk = 0
              · subst hB0; have : B_leaf = 0 := by omega
                subst this; simp [contrib, bitsToNat]
              · have hfun : (fun b : Fin B_blk => f
                    ⟨g.1 * B_blk + b.1, by
                      have h1 : (g.1 + 1) * B_blk ≤ (G_blk + 1) * B_blk := Nat.mul_le_mul_right B_blk (by omega)
                      rw [Nat.add_mul, one_mul] at h1; omega⟩) =
                    (fun b : Fin B_blk => if hb : b.1 < B_leaf then
                      x ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
                        have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                          have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                          rw [Nat.add_mul, one_mul] at this; omega
                        have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
                          have := Nat.mul_le_mul_right G_blk h1
                          rw [Nat.add_mul, one_mul] at this; omega
                        have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                            C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                        rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
                      else false) := by
                  funext b; dsimp only [f, wire]
                  have hdiv : (g.1 * B_blk + b.1) / B_blk = g.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB0),
                      Nat.div_eq_of_lt b.2, zero_add]
                  have hmod : (g.1 * B_blk + b.1) % B_blk = b.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
                  simp only [hB0, ↓reduceDIte, hdiv, hmod, g.2]
                  split_ifs <;> simp [hZ]
                rw [hfun]
                exact hZExt hLB (fun b : Fin B_leaf =>
                  x ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
                    have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                      have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                      rw [Nat.add_mul, one_mul] at this; omega
                    have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
                      have := Nat.mul_le_mul_right G_blk h1
                      rw [Nat.add_mul, one_mul] at this; omega
                    have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                        C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                    rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩)
            have htot_eq : (fun b : Fin B_blk => f
                ⟨G_blk * B_blk + b.1, by rw [Nat.add_mul, one_mul]; omega⟩) =
                (fun b : Fin B_blk => assign (vHost c v b)) := by
              funext b
              have hBpos : B_blk ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) b.2)
              dsimp only [f, wire]
              have hdiv : (G_blk * B_blk + b.1) / B_blk = G_blk := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hBpos),
                  Nat.div_eq_of_lt b.2, zero_add]
              have hmod : (G_blk * B_blk + b.1) % B_blk = b.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
              simp [hBpos, hdiv, hmod]
            simp only [hsum_eq, htot_eq] at hM
            have hval : bitsToNat (fun b : Fin B_blk => assign (vHost c v b)) = hostVal c v := by
              by_contra hc; simp only [Ne.symm hc, ↓reduceIte] at hM; exact zero_ne_one hM
            exact bitsToNat_injective (hval.trans (bitsToNat_natToBits (hHostLt c v)).symm)
          have hGlobEq : ∀ c,
              (fun b : Fin B_glob => assign (vGlob c b)) =
              (fun b : Fin B_glob => Nat.testBit (globVal c) b.1) := by
            intro c
            let f : Fin ((H + 1) * B_glob) → Bool :=
              fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inl c))) p)
            have hM : N_sumH.eval f = 1 := hall (Sum.inr (Sum.inr (Sum.inl c))) (by intro h; cases h)
            rw [hHE] at hM; dsimp only [sumH] at hM
            have hsum_eq : (∑ v : Fin H, bitsToNat fun b : Fin B_glob =>
                f ⟨v.1 * B_glob + b.1, by
                  have h1 : (v.1 + 1) * B_glob ≤ (H + 1) * B_glob := Nat.mul_le_mul_right B_glob (by omega)
                  rw [Nat.add_mul, one_mul] at h1; omega⟩) = globVal c := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hB0 : B_glob = 0
              · subst hB0; have : B_blk = 0 := by omega
                have hlt := hHostLt c v; rw [this] at hlt; simp at hlt
                simp [bitsToNat, hlt]
              · have hfun : (fun b : Fin B_glob => f
                    ⟨v.1 * B_glob + b.1, by
                      have h1 : (v.1 + 1) * B_glob ≤ (H + 1) * B_glob := Nat.mul_le_mul_right B_glob (by omega)
                      rw [Nat.add_mul, one_mul] at h1; omega⟩) =
                    (fun b : Fin B_glob => if hb : b.1 < B_blk then
                      Nat.testBit (hostVal c v) b.1 else false) := by
                  funext b; dsimp only [f, wire]
                  have hdiv : (v.1 * B_glob + b.1) / B_glob = v.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB0),
                      Nat.div_eq_of_lt b.2, zero_add]
                  have hmod : (v.1 * B_glob + b.1) % B_glob = b.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
                  simp only [hB0, ↓reduceDIte, hdiv, hmod, v.2]
                  split_ifs with hb
                  · exact congrFun (hHostEq c v) ⟨b.1, hb⟩
                  · exact hZ
                rw [hfun, hZExt hBG (fun b : Fin B_blk => Nat.testBit (hostVal c v) b.1),
                  bitsToNat_natToBits (hHostLt c v)]
            have htot_eq : (fun b : Fin B_glob => f
                ⟨H * B_glob + b.1, by rw [Nat.add_mul, one_mul]; omega⟩) =
                (fun b : Fin B_glob => assign (vGlob c b)) := by
              funext b
              have hBpos : B_glob ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) b.2)
              dsimp only [f, wire]
              have hdiv : (H * B_glob + b.1) / B_glob = H := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hBpos),
                  Nat.div_eq_of_lt b.2, zero_add]
              have hmod : (H * B_glob + b.1) % B_glob = b.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
              simp [hBpos, hdiv, hmod]
            simp only [hsum_eq, htot_eq] at hM
            have hval : bitsToNat (fun b : Fin B_glob => assign (vGlob c b)) = globVal c := by
              by_contra hc; simp only [Ne.symm hc, ↓reduceIte] at hM; exact zero_ne_one hM
            exact bitsToNat_injective (hval.trans (bitsToNat_natToBits (hGlobLt c)).symm)
          have hGoodEq : ∀ c, assign (vGood c) = decide (globVal c ≤ bound) := by
            intro c
            let f : Fin (2 * B_glob + 1) → Bool :=
              fun p => Sum.elim assign x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))) p)
            have hM : N_leG.eval f = 1 := hall (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))) (by intro h; cases h)
            rw [hLE] at hM; dsimp only [leG] at hM
            have ha : (fun b : Fin B_glob => f ⟨b.1, by omega⟩) =
                (fun b : Fin B_glob => Nat.testBit (globVal c) b.1) := by
              funext b; dsimp only [f, wire]; simp [b.2, congrFun (hGlobEq c) b]
            have hb : (fun b : Fin B_glob => f ⟨B_glob + b.1, by omega⟩) =
                (fun b : Fin B_glob => x ⟨C_cand * H * G_blk * B_leaf + b.1, by dsimp only [totIn]; omega⟩) := by
              funext b; dsimp only [f, wire]
              have h1 : ¬ (B_glob + b.1 < B_glob) := by omega
              have h2 : B_glob + b.1 < 2 * B_glob := by omega
              simp [h1, h2]
            have hc : f ⟨2 * B_glob, by omega⟩ = assign (vGood c) := by
              dsimp only [f, wire]
              have h1 : ¬ (2 * B_glob < B_glob) := by omega
              have h2 : ¬ (2 * B_glob < 2 * B_glob) := by omega
              simp [h1, h2]
            simp only [ha, hb, hc, bitsToNat_natToBits (hGlobLt c)] at hM
            dsimp only [bound]
            by_contra hne; simp only [hne, ↓reduceIte] at hM; exact zero_ne_one hM
          funext u
          rcases u with ⟨⟩ | ⟨c, v, b⟩ | ⟨c, b⟩ | c
          · exact hZ
          · exact congrFun (hHostEq c v) b
          · exact congrFun (hGlobEq c) b
          · exact hGoodEq c
        · rintro rfl m hm
          rcases m with ⟨⟩ | ⟨c, v⟩ | c | c | ⟨⟩
          · dsimp only [arity, net, Sum.elim, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          · let f : Fin ((G_blk + 1) * B_blk) → Bool :=
              fun p => Sum.elim good x (wire (Sum.inr (Sum.inl (c, v))) p)
            change N_sumG.eval f = 1; rw [hGE]; dsimp only [sumG]
            refine if_pos ?_
            have hL : (∑ g : Fin G_blk, bitsToNat fun b : Fin B_blk =>
                f ⟨g.1 * B_blk + b.1, by
                  have h1 : (g.1 + 1) * B_blk ≤ (G_blk + 1) * B_blk := Nat.mul_le_mul_right B_blk (by omega)
                  rw [Nat.add_mul, one_mul] at h1; omega⟩) = hostVal c v := by
              refine Finset.sum_congr rfl fun g _ => ?_
              by_cases hB0 : B_blk = 0
              · subst hB0; have : B_leaf = 0 := by omega
                subst this; simp [contrib, bitsToNat]
              · have hfun : (fun b : Fin B_blk => f
                    ⟨g.1 * B_blk + b.1, by
                      have h1 : (g.1 + 1) * B_blk ≤ (G_blk + 1) * B_blk := Nat.mul_le_mul_right B_blk (by omega)
                      rw [Nat.add_mul, one_mul] at h1; omega⟩) =
                    (fun b : Fin B_blk => if hb : b.1 < B_leaf then
                      x ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
                        have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                          have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                          rw [Nat.add_mul, one_mul] at this; omega
                        have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
                          have := Nat.mul_le_mul_right G_blk h1
                          rw [Nat.add_mul, one_mul] at this; omega
                        have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                            C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                        rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
                      else false) := by
                  funext b; dsimp only [f, wire]
                  have hdiv : (g.1 * B_blk + b.1) / B_blk = g.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB0),
                      Nat.div_eq_of_lt b.2, zero_add]
                  have hmod : (g.1 * B_blk + b.1) % B_blk = b.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
                  simp only [hB0, ↓reduceDIte, hdiv, hmod, g.2]
                  split_ifs <;> rfl
                rw [hfun]
                exact hZExt hLB (fun b : Fin B_leaf =>
                  x ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
                    have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                      have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                      rw [Nat.add_mul, one_mul] at this; omega
                    have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
                      have := Nat.mul_le_mul_right G_blk h1
                      rw [Nat.add_mul, one_mul] at this; omega
                    have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                        C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                    rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩)
            have hR : (fun b : Fin B_blk => f
                ⟨G_blk * B_blk + b.1, by rw [Nat.add_mul, one_mul]; omega⟩) =
                (fun b : Fin B_blk => Nat.testBit (hostVal c v) b.1) := by
              funext b
              have hBpos : B_blk ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) b.2)
              dsimp only [f, wire]
              have hdiv : (G_blk * B_blk + b.1) / B_blk = G_blk := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hBpos),
                  Nat.div_eq_of_lt b.2, zero_add]
              have hmod : (G_blk * B_blk + b.1) % B_blk = b.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
              simp [hBpos, hdiv, hmod, good, vHost]
            rw [hL, hR, bitsToNat_natToBits (hHostLt c v)]
          · let f : Fin ((H + 1) * B_glob) → Bool :=
              fun p => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inl c))) p)
            change N_sumH.eval f = 1; rw [hHE]; dsimp only [sumH]
            refine if_pos ?_
            have hL : (∑ v : Fin H, bitsToNat fun b : Fin B_glob =>
                f ⟨v.1 * B_glob + b.1, by
                  have h1 : (v.1 + 1) * B_glob ≤ (H + 1) * B_glob := Nat.mul_le_mul_right B_glob (by omega)
                  rw [Nat.add_mul, one_mul] at h1; omega⟩) = globVal c := by
              refine Finset.sum_congr rfl fun v _ => ?_
              by_cases hB0 : B_glob = 0
              · subst hB0; have : B_blk = 0 := by omega
                have hlt := hHostLt c v; rw [this] at hlt; simp at hlt
                simp [bitsToNat, hlt]
              · have hfun : (fun b : Fin B_glob => f
                    ⟨v.1 * B_glob + b.1, by
                      have h1 : (v.1 + 1) * B_glob ≤ (H + 1) * B_glob := Nat.mul_le_mul_right B_glob (by omega)
                      rw [Nat.add_mul, one_mul] at h1; omega⟩) =
                    (fun b : Fin B_glob => if hb : b.1 < B_blk then Nat.testBit (hostVal c v) b.1 else false) := by
                  funext b; dsimp only [f, wire]
                  have hdiv : (v.1 * B_glob + b.1) / B_glob = v.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hB0),
                      Nat.div_eq_of_lt b.2, zero_add]
                  have hmod : (v.1 * B_glob + b.1) % B_glob = b.1 := by
                    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
                  simp only [hB0, ↓reduceDIte, hdiv, hmod, v.2]
                  split_ifs <;> rfl
                rw [hfun, hZExt hBG (fun b : Fin B_blk => Nat.testBit (hostVal c v) b.1),
                  bitsToNat_natToBits (hHostLt c v)]
            have hR : (fun b : Fin B_glob => f
                ⟨H * B_glob + b.1, by rw [Nat.add_mul, one_mul]; omega⟩) =
                (fun b : Fin B_glob => Nat.testBit (globVal c) b.1) := by
              funext b
              have hBpos : B_glob ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) b.2)
              dsimp only [f, wire]
              have hdiv : (H * B_glob + b.1) / B_glob = H := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hBpos),
                  Nat.div_eq_of_lt b.2, zero_add]
              have hmod : (H * B_glob + b.1) % B_glob = b.1 := by
                rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
              simp [hBpos, hdiv, hmod, good, vGlob]
            rw [hL, hR, bitsToNat_natToBits (hGlobLt c)]
          · let f : Fin (2 * B_glob + 1) → Bool :=
              fun p => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inl c)))) p)
            change N_leG.eval f = 1; rw [hLE]; dsimp only [leG]
            have ha : (fun b : Fin B_glob => f ⟨b.1, by omega⟩) =
                (fun b : Fin B_glob => Nat.testBit (globVal c) b.1) := by
              funext b; dsimp only [f, wire]; simp [b.2, good, vGlob]
            have hb : (fun b : Fin B_glob => f ⟨B_glob + b.1, by omega⟩) =
                (fun b : Fin B_glob => x ⟨C_cand * H * G_blk * B_leaf + b.1, by dsimp only [totIn]; omega⟩) := by
              funext b; dsimp only [f, wire]
              have h1 : ¬ (B_glob + b.1 < B_glob) := by omega
              have h2 : B_glob + b.1 < 2 * B_glob := by omega
              simp [h1, h2]
            have hc : f ⟨2 * B_glob, by omega⟩ = decide (globVal c ≤ bound) := by
              dsimp only [f, wire]
              have h1 : ¬ (2 * B_glob < B_glob) := by omega
              have h2 : ¬ (2 * B_glob < 2 * B_glob) := by omega
              simp [h1, h2, good, vGood]
            simp only [ha, hb, hc, bitsToNat_natToBits (hGlobLt c), bound, ↓reduceIte]
          · exact absurd rfl hm
      by_cases hg : assign = good
      · rw [if_pos hg]; subst hg
        have hfg_eq : (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).eval
            (fun p => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) p)) =
            twoLevelFirstGoodFun x := by
          let f : Fin (C_cand + L_c) → Bool :=
            fun p => Sum.elim good x (wire (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) p)
          change N_fg.eval f = _; rw [hFGE]; dsimp only [fgF, twoLevelFirstGoodFun]
          have hidx : bitsToNat (fun b : Fin L_c => f ⟨C_cand + b.1, by omega⟩) =
              bitsToNat (fun b : Fin L_c =>
                x ⟨C_cand * H * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩) := by
            congr 1; funext b; dsimp only [f, wire]
            have : ¬ (C_cand + b.1 < C_cand) := by omega
            simp [this]
          have hgd : ∀ j : Fin C_cand, f ⟨j.1, by omega⟩ = decide (globVal j ≤ bound) := by
            intro j; dsimp only [f, wire]; simp [j.2, good, vGood]
          simp only [hidx]
          split_ifs with hlt h1 h2 h2
          · rfl
          · exfalso; apply h2
            refine ⟨of_decide_eq_true (by have := h1.1; rw [hgd ⟨_, hlt⟩] at this; exact this), fun c' hc' => ?_⟩
            exact of_decide_eq_false (by have := h1.2 c' hc'; rw [hgd c'] at this; exact this)
          · exfalso; apply h1
            refine ⟨by rw [hgd ⟨_, hlt⟩]; exact decide_eq_true h2.1, fun c' hc' => ?_⟩
            rw [hgd c']; exact decide_eq_false (h2.2 c' hc')
          · rfl
          · rfl
        have hfg_iff : (∀ m : Mod, (net m).eval (fun p => Sum.elim good x (wire m p)) = 1) ↔
            twoLevelFirstGoodFun x = 1 := by
          constructor
          · intro hall; rw [← hfg_eq]; exact hall (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
          · intro h1 m
            by_cases hm : m = Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
            · subst hm; exact hfg_eq.trans h1
            · exact hNonFG.mpr rfl m hm
        have hfg01 : twoLevelFirstGoodFun x = 0 ∨ twoLevelFirstGoodFun x = 1 := by
          dsimp only [twoLevelFirstGoodFun]; split_ifs <;> simp
        by_cases h1 : twoLevelFirstGoodFun x = 1
        · rw [if_pos (hfg_iff.mpr h1), h1]
        · rw [if_neg (mt hfg_iff.mp h1), hfg01.resolve_right h1]
      · rw [if_neg hg, if_neg (fun hall => hg (hNonFG.mp (fun m _ => hall m)))]
    simp_rw [hterm]
    exact sum_ite_eq_val good (twoLevelFirstGoodFun x)
  -- Size bound (with `1 ≤ H`!)
  have hModSum : (∑ m : Mod, 3 * (net m).size) ≤
      6 + 3 * C_cand * H * (C_arith * (G_blk + 1) * (B_blk + 1)) +
      3 * C_cand * (C_arith * (H + 1) * (B_glob + 1)) +
      3 * C_cand * (C_arith * (B_glob + 1)) +
      3 * (C_arith * (C_cand + 1) * (L_c + 1)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have s0 : (∑ _u : Unit, 3 * (net (Sum.inl ())).size) = 6 := by
      rw [Fintype.sum_unique]; rfl
    have s1 : (∑ _p : Fin C_cand × Fin H, 3 * (net (Sum.inr (Sum.inl _p))).size) ≤
        3 * C_cand * H * (C_arith * (G_blk + 1) * (B_blk + 1)) := by
      have hG := hSum G_blk B_blk
      change (∑ _p : Fin C_cand × Fin H, 3 * N_sumG.size) ≤ _
      have : (∑ _p : Fin C_cand × Fin H, 3 * N_sumG.size) = 3 * C_cand * H * netVol K sumG := by
        rw [hGSz]; simp [Fintype.card_prod]; ring
      rw [this]; exact Nat.mul_le_mul_left _ hG
    have s2 : (∑ _c : Fin C_cand, 3 * (net (Sum.inr (Sum.inr (Sum.inl _c)))).size) ≤
        3 * C_cand * (C_arith * (H + 1) * (B_glob + 1)) := by
      have hH := hSum H B_glob
      change (∑ _c : Fin C_cand, 3 * N_sumH.size) ≤ _
      have : (∑ _c : Fin C_cand, 3 * N_sumH.size) = 3 * C_cand * netVol K sumH := by
        rw [hHSz]; simp; ring
      rw [this]; exact Nat.mul_le_mul_left _ hH
    have s3 : (∑ _c : Fin C_cand, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl _c))))).size) ≤
        3 * C_cand * (C_arith * (B_glob + 1)) := by
      have hL := hLe B_glob
      change (∑ _c : Fin C_cand, 3 * N_leG.size) ≤ _
      have : (∑ _c : Fin C_cand, 3 * N_leG.size) = 3 * C_cand * netVol K leG := by
        rw [hLSz]; simp; ring
      rw [this]; exact Nat.mul_le_mul_left _ hL
    have s4 : (∑ _u : Unit, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).size) ≤
        3 * (C_arith * (C_cand + 1) * (L_c + 1)) := by
      have hF := hFG C_cand L_c
      rw [Fintype.sum_unique]; change 3 * N_fg.size ≤ _; rw [hFGSz]
      exact Nat.mul_le_mul_left 3 hF
    change (∑ _u : Unit, 3 * (net (Sum.inl ())).size) +
      ((∑ _p : Fin C_cand × Fin H, 3 * (net (Sum.inr (Sum.inl _p))).size) +
      ((∑ _c : Fin C_cand, 3 * (net (Sum.inr (Sum.inr (Sum.inl _c)))).size) +
      ((∑ _c : Fin C_cand, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inl _c))))).size) +
       (∑ _u : Unit, 3 * (net (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))).size)))) ≤ _
    omega
  have hCardInt : Fintype.card IntVar = 1 + C_cand * H * B_blk + C_cand * B_glob + C_cand := by
    dsimp only [IntVar]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
    ring
  have hC_Bglob : C_cand * (B_glob + 1) ≤ C_cand * H * (B_glob + 1) := by
    calc C_cand * (B_glob + 1) = C_cand * 1 * (B_glob + 1) := by ring
      _ ≤ C_cand * H * (B_glob + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHpos)
  have hCH_Bblk : C_cand * H * (B_blk + 1) ≤ C_cand * H * (B_glob + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hLeaf : C_cand * H * G_blk * B_leaf ≤ C_cand * H * G_blk * (B_blk + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hCH_Bblk2 : C_cand * H * B_blk ≤ C_cand * H * (B_glob + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have hC_Bglob2 : C_cand * B_glob ≤ C_cand * H * (B_glob + 1) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) hC_Bglob
  have hC_le : C_cand ≤ (C_cand + 1) * (L_c + 1) := by
    calc C_cand ≤ C_cand + 1 := by omega
      _ = (C_cand + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (C_cand + 1) * (L_c + 1) := Nat.mul_le_mul_left _ (by omega)
  have hL_le : L_c ≤ (C_cand + 1) * (L_c + 1) := by
    calc L_c ≤ L_c + 1 := by omega
      _ = 1 * (L_c + 1) := (Nat.one_mul _).symm
      _ ≤ (C_cand + 1) * (L_c + 1) := Nat.mul_le_mul_right _ (by omega)
  calc netVol K twoLevelFirstGoodFun ≤ N.size := netVol_le_of_exists N hNt hEq
    _ ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + totIn := hNsz
    _ ≤ (20 * C_arith + 20) * (C_cand * (H * G_blk * (B_blk + 1) + H * (B_glob + 1)) +
          (C_cand + 1) * (L_c + 1) + B_glob + 1) := by
        rw [hCardInt]; dsimp only [totIn]
        set X := C_cand * H * G_blk * (B_blk + 1)
        set Y := C_cand * H * (B_glob + 1)
        set Z := (C_cand + 1) * (L_c + 1)
        have h1 : 3 * C_cand * H * (C_arith * (G_blk + 1) * (B_blk + 1)) =
            3 * C_arith * X + 3 * C_arith * (C_cand * H * (B_blk + 1)) := by ring
        have h2 : 3 * C_cand * (C_arith * (H + 1) * (B_glob + 1)) =
            3 * C_arith * Y + 3 * C_arith * (C_cand * (B_glob + 1)) := by ring
        have h3 : 3 * C_cand * (C_arith * (B_glob + 1)) =
            3 * C_arith * (C_cand * (B_glob + 1)) := by ring
        have h4 : 3 * C_arith * (C_cand * H * (B_blk + 1)) ≤ 3 * C_arith * Y :=
          Nat.mul_le_mul_left _ hCH_Bblk
        have h5 : 3 * C_arith * (C_cand * (B_glob + 1)) ≤ 3 * C_arith * Y :=
          Nat.mul_le_mul_left _ hC_Bglob
        have h6 : 3 * (C_arith * (C_cand + 1) * (L_c + 1)) = 3 * C_arith * Z := by ring
        have hR : (20 * C_arith + 20) * (C_cand * (H * G_blk * (B_blk + 1) + H * (B_glob + 1)) +
              (C_cand + 1) * (L_c + 1) + B_glob + 1) =
            20 * C_arith * X + 20 * C_arith * Y + 20 * C_arith * Z + 20 * C_arith * B_glob + 20 * C_arith +
            20 * X + 20 * Y + 20 * Z + 20 * B_glob + 20 := by ring
        have hX0 : 3 * C_arith * X ≤ 20 * C_arith * X := Nat.mul_le_mul_right X (by omega)
        have hY0 : 12 * C_arith * Y ≤ 20 * C_arith * Y := Nat.mul_le_mul_right Y (by omega)
        have hY_sum : 4 * (3 * C_arith * Y) = 12 * C_arith * Y := by ring
        have hZ0 : 3 * C_arith * Z ≤ 20 * C_arith * Z := Nat.mul_le_mul_right Z (by omega)
        rw [hR]; omega

/-! ## Section 6: Part 4 (`prefixIncFun` and `runExpandFun`) -/

private lemma prefixIncFun_bound {K : Type} [Field K] (C_arith : ℕ) (hCa : 1 ≤ C_arith)
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      netVol K leFun ≤ C_arith * (B + 1))
    (N_t B_own : ℕ) :
    let slotW : ℕ := 1 + B_own
    let prefixIncFun : (Fin (N_t * slotW) → Bool) → K := fun input =>
      let act (i : Fin N_t) : Bool :=
        input ⟨i.1 * slotW, by
          have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
      let owner (i : Fin N_t) : ℕ :=
        bitsToNat fun b : Fin B_own =>
          input ⟨i.1 * slotW + 1 + b.1, by
            have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
      if ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
          act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
      then 1 else 0
    netVol K prefixIncFun ≤ (10 * C_arith + 20) * (N_t + 1) * (B_own + 1) := by
  intro slotW prefixIncFun
  let leOwn : (Fin (2 * B_own + 1) → Bool) → K := fun x =>
    if x ⟨2 * B_own, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_own => x ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_own => x ⟨B_own + i.1, by omega⟩))
    then 1 else 0
  obtain ⟨N_le, hLT, hLE, hLSz⟩ := netVol_exists_optimal leOwn
  let IntVar := Unit ⊕ Fin N_t
  let Mod := Unit ⊕ Fin N_t ⊕ Fin N_t
  let arity : Mod → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2 * B_own + 1) (fun _ => 3))
  let net : ∀ m : Mod, TensorNet K (arity m) := fun m =>
    match m with
    | Sum.inl () => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    | Sum.inr (Sum.inl _) => N_le
    | Sum.inr (Sum.inr _) => singleVertNet 3 (fun a => if a 0 = true → a 1 = true ∧ a 2 = false then 1 else 0)
  let wire : ∀ m : Mod, Fin (arity m) → IntVar ⊕ Fin (N_t * slotW) := fun m =>
    match m with
    | Sum.inl () => fun _ => Sum.inl (Sum.inl ())
    | Sum.inr (Sum.inl i) => fun q =>
        if hi : i.1 + 1 < N_t then
          if hq1 : q.1 < B_own then
            Sum.inr ⟨(i.1 + 1) * slotW + 1 + q.1, by
              have h1 : (i.1 + 1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
          else if hq2 : q.1 < 2 * B_own then
            Sum.inr ⟨i.1 * slotW + 1 + (q.1 - B_own), by
              have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
          else Sum.inl (Sum.inr i)
        else
          if q.1 < 2 * B_own then Sum.inl (Sum.inl ()) else Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inr i) => fun q =>
        if hi : i.1 + 1 < N_t then
          if q.1 = 0 then
            Sum.inr ⟨(i.1 + 1) * slotW, by
              have h1 : (i.1 + 1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
          else if q.1 = 1 then
            Sum.inr ⟨i.1 * slotW, by
              have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
          else Sum.inl (Sum.inr i)
        else Sum.inl (Sum.inl ())
  have hTriv : ∀ m : Mod, (net m).isTrivalent := fun m => by
    rcases m with ⟨⟩ | i | i
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
    · exact hLT
    · dsimp only [arity, net, Sum.elim]; exact singleVertNet_isTrivalent (by omega) _
  obtain ⟨N, hNt, hNe, hNsz⟩ := compileTrivModNet IntVar Mod arity net hTriv wire
  have hEq : N.eval = prefixIncFun := by
    funext x; rw [hNe x]
    let act (i : Fin N_t) : Bool :=
      x ⟨i.1 * slotW, by
        have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
    let owner (i : Fin N_t) : ℕ :=
      bitsToNat fun b : Fin B_own =>
        x ⟨i.1 * slotW + 1 + b.1, by
          have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
    let good : IntVar → Bool := Sum.elim (fun _ => false) fun i =>
      if hi : i.1 + 1 < N_t then decide (owner ⟨i.1 + 1, hi⟩ ≤ owner i) else true
    have hterm : ∀ assign : IntVar → Bool,
        (∏ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p))) =
        if assign = good then prefixIncFun x else 0 := by
      intro assign
      have h01 : ∀ m : Mod,
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 0 ∨
          (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1 := fun m => by
        rcases m with ⟨⟩ | i | i
        · dsimp only [arity, net, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
        · change N_le.eval _ = 0 ∨ N_le.eval _ = 1; rw [hLE]; dsimp only [leOwn]; split_ifs <;> simp
        · dsimp only [arity, net, Sum.elim]; rw [singleVertNet_eval]; split_ifs <;> simp
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hIff : (∀ m : Mod, (net m).eval (fun p => Sum.elim assign x (wire m p)) = 1) ↔
          (assign = good ∧
            ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
              act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩) := by
        constructor
        · intro hall
          have hZ : assign (Sum.inl ()) = false := by
            have h1 := hall (Sum.inl ()); dsimp only [arity, net, Sum.elim, wire] at h1
            rw [singleVertNet_eval] at h1; simp only [Sum.elim_inl] at h1
            by_contra hc; simp only [hc, ↓reduceIte] at h1; exact zero_ne_one h1
          have hL : ∀ i : Fin N_t, assign (Sum.inr i) = good (Sum.inr i) := by
            intro i
            let f : Fin (2 * B_own + 1) → Bool :=
              fun p => Sum.elim assign x (wire (Sum.inr (Sum.inl i)) p)
            have h1 : N_le.eval f = 1 := hall (Sum.inr (Sum.inl i))
            rw [hLE] at h1; dsimp only [leOwn] at h1
            by_cases hi : i.1 + 1 < N_t
            · have ha : (fun b : Fin B_own => f ⟨b.1, by omega⟩) =
                  (fun b : Fin B_own => x ⟨(i.1 + 1) * slotW + 1 + b.1, by
                    have h1' : (i.1 + 1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [slotW] at h1' ⊢; omega⟩) := by
                funext b; dsimp only [f, wire]; simp [hi, b.2]
              have hb : (fun b : Fin B_own => f ⟨B_own + b.1, by omega⟩) =
                  (fun b : Fin B_own => x ⟨i.1 * slotW + 1 + b.1, by
                    have h1' : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [slotW] at h1' ⊢; omega⟩) := by
                funext b; dsimp only [f, wire]
                have hlt1 : ¬ (B_own + b.1 < B_own) := by omega
                have hlt2 : B_own + b.1 < 2 * B_own := by omega
                simp [hi, hlt1, hlt2]
              have hc : f ⟨2 * B_own, by omega⟩ = assign (Sum.inr i) := by
                dsimp only [f, wire]
                have h1' : ¬ (2 * B_own < B_own) := by omega
                have h2' : ¬ (2 * B_own < 2 * B_own) := by omega
                simp [hi, h1', h2']
              simp only [ha, hb, hc] at h1
              have hres : assign (Sum.inr i) = decide (owner ⟨i.1 + 1, hi⟩ ≤ owner i) := by
                dsimp only [owner]
                by_contra hne; simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
              simpa [good, hi] using hres
            · have ha : (fun b : Fin B_own => f ⟨b.1, by omega⟩) = (fun _ => false) := by
                funext b; dsimp only [f, wire]
                have hlt : b.1 < 2 * B_own := by omega
                simp [hi, hlt, hZ]
              have hb : (fun b : Fin B_own => f ⟨B_own + b.1, by omega⟩) = (fun _ => false) := by
                funext b; dsimp only [f, wire]
                have hlt : B_own + b.1 < 2 * B_own := by omega
                simp [hi, hlt, hZ]
              have hc : f ⟨2 * B_own, by omega⟩ = assign (Sum.inr i) := by
                dsimp only [f, wire]; simp [hi]
              simp only [ha, hb, hc, bitsToNat_zero, le_refl, decide_true] at h1
              have hres : assign (Sum.inr i) = true := by
                by_contra hne; simp only [hne, ↓reduceIte] at h1; exact zero_ne_one h1
              simpa [good, hi] using hres
          have hAss : assign = good := by
            funext u; rcases u with ⟨⟩ | i
            · exact hZ
            · exact hL i
          refine ⟨hAss, fun i hi hact' => ?_⟩
          have hC := hall (Sum.inr (Sum.inr i)); dsimp only [arity, net, Sum.elim, wire] at hC
          rw [singleVertNet_eval] at hC
          simp only [hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one,
            Nat.one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl,
            hL i, good] at hC
          dsimp only [act] at hact' ⊢
          have hboth : x ⟨i.1 * slotW, by
              have h1 : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩ = true ∧
              decide (owner ⟨i.1 + 1, hi⟩ ≤ owner i) = false := by
            by_contra hc; simp only [hact', true_imp_iff, hc, ↓reduceIte] at hC; exact zero_ne_one hC
          exact ⟨hboth.1, by have := of_decide_eq_false hboth.2; omega⟩
        · rintro ⟨rfl, hP⟩ m
          rcases m with ⟨⟩ | i | i
          · dsimp only [arity, net, Sum.elim, wire]; rw [singleVertNet_eval]; exact if_pos rfl
          · let f : Fin (2 * B_own + 1) → Bool :=
              fun p => Sum.elim good x (wire (Sum.inr (Sum.inl i)) p)
            change N_le.eval f = 1; rw [hLE]; dsimp only [leOwn]
            by_cases hi : i.1 + 1 < N_t
            · have ha : (fun b : Fin B_own => f ⟨b.1, by omega⟩) =
                  (fun b : Fin B_own => x ⟨(i.1 + 1) * slotW + 1 + b.1, by
                    have h1' : (i.1 + 1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [slotW] at h1' ⊢; omega⟩) := by
                funext b; dsimp only [f, wire]; simp [hi, b.2]
              have hb : (fun b : Fin B_own => f ⟨B_own + b.1, by omega⟩) =
                  (fun b : Fin B_own => x ⟨i.1 * slotW + 1 + b.1, by
                    have h1' : (i.1 + 1) * slotW ≤ N_t * slotW := Nat.mul_le_mul_right slotW (by omega)
                    rw [Nat.add_mul, one_mul] at h1'; dsimp only [slotW] at h1' ⊢; omega⟩) := by
                funext b; dsimp only [f, wire]
                have hlt1 : ¬ (B_own + b.1 < B_own) := by omega
                have hlt2 : B_own + b.1 < 2 * B_own := by omega
                simp [hi, hlt1, hlt2]
              have hc : f ⟨2 * B_own, by omega⟩ = good (Sum.inr i) := by
                dsimp only [f, wire]
                have h1' : ¬ (2 * B_own < B_own) := by omega
                have h2' : ¬ (2 * B_own < 2 * B_own) := by omega
                simp [hi, h1', h2']
              simp only [ha, hb, hc, good, Sum.elim_inr, hi, owner, ↓reduceDIte, ↓reduceIte]
            · have ha : (fun b : Fin B_own => f ⟨b.1, by omega⟩) = (fun _ => false) := by
                funext b; dsimp only [f, wire]
                have hlt : b.1 < 2 * B_own := by omega
                simp [hi, hlt, good]
              have hb : (fun b : Fin B_own => f ⟨B_own + b.1, by omega⟩) = (fun _ => false) := by
                funext b; dsimp only [f, wire]
                have hlt : B_own + b.1 < 2 * B_own := by omega
                simp [hi, hlt, good]
              have hc : f ⟨2 * B_own, by omega⟩ = good (Sum.inr i) := by
                dsimp only [f, wire]; simp [hi]
              simp only [ha, hb, hc, bitsToNat_zero, le_refl, decide_true, good, Sum.elim_inr, hi, ↓reduceDIte, ↓reduceIte]
          · dsimp only [arity, net, Sum.elim, wire]; rw [singleVertNet_eval]
            by_cases hi : i.1 + 1 < N_t
            · refine if_pos fun hact' => ?_
              simp only [hi, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr] at hact'
              obtain ⟨ha1, hlt⟩ := hP i hi hact'
              simp only [hi, ↓reduceDIte, Fin.val_one, Nat.one_ne_zero, ↓reduceIte, Sum.elim_inr,
                Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Sum.elim_inl, good]
              exact ⟨ha1, decide_eq_false (by omega)⟩
            · refine if_pos fun hc => ?_; simp [hi, good] at hc
      by_cases hg : assign = good
      · rw [if_pos hg]; dsimp only [prefixIncFun]
        by_cases hP : ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
            act ⟨i.1 + 1, hi⟩ = true → act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
        · rw [if_pos (hIff.mpr ⟨hg, hP⟩), if_pos hP]
        · rw [if_neg (fun h => hP (hIff.mp h).2), if_neg hP]
      · rw [if_neg hg, if_neg (fun h => hg (hIff.mp h).1)]
    simp_rw [hterm]
    exact sum_ite_eq_val good (prefixIncFun x)
  have hMod : (∑ m : Mod, 3 * (net m).size) ≤ 6 + 3 * N_t * (C_arith * (B_own + 1)) + 12 * N_t := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique]
    have h0 : 3 * (net (Sum.inl default)).size = 6 := rfl
    have h1 : (∑ _i : Fin N_t, 3 * (net (Sum.inr (Sum.inl _i))).size) ≤ 3 * N_t * (C_arith * (B_own + 1)) := by
      change (∑ _i : Fin N_t, 3 * N_le.size) ≤ _
      have : (∑ _i : Fin N_t, 3 * N_le.size) = 3 * N_t * netVol K leOwn := by rw [hLSz]; simp; ring
      rw [this]; exact Nat.mul_le_mul_left _ (hLe B_own)
    have h2 : (∑ _i : Fin N_t, 3 * (net (Sum.inr (Sum.inr _i))).size) = 12 * N_t := by
      have : ∀ i : Fin N_t, 3 * (net (Sum.inr (Sum.inr i))).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    rw [h0, h2]; omega
  have hCard : Fintype.card IntVar = 1 + N_t := by simp [IntVar]
  calc netVol K prefixIncFun ≤ N.size := netVol_le_of_exists N hNt hEq
    _ ≤ (∑ m : Mod, 3 * (net m).size) + Fintype.card IntVar + N_t * slotW := hNsz
    _ ≤ (10 * C_arith + 20) * (N_t + 1) * (B_own + 1) := by
        rw [hCard]; dsimp only [slotW]
        have h1 : 3 * N_t * (C_arith * (B_own + 1)) ≤ 3 * C_arith * (N_t + 1) * (B_own + 1) := by
          have : 3 * N_t * (C_arith * (B_own + 1)) = 3 * C_arith * N_t * (B_own + 1) := by ring
          rw [this]; nlinarith
        nlinarith

/-! ### `runExpandFun` inductive Var/Mod types and proof -/

private inductive RunVar (R T_buf B_pos : ℕ) : Type
  | vFalse
  | vTrue
  | vPref (i : Fin (R + 1)) (b : Fin B_pos)
  | vLenZero (x : Fin R)
  | vLenPos (x : Fin R)
  | vRem (pos : Fin T_buf) (b : Fin B_pos)
  | vRemDec (pos : Fin T_buf) (b : Fin B_pos)
  | vOffInc (pos : Fin T_buf) (b : Fin B_pos)
  | vOffZero (pos : Fin T_buf)
  | vRemGt1 (pos : Fin T_buf)
  | vCont (pos : Fin T_buf)
  | vIsStart (pos : Fin T_buf)
  | vPosLt (pos : Fin T_buf)
  deriving DecidableEq

private def runVarEquiv (R T_buf B_pos : ℕ) :
    RunVar R T_buf B_pos ≃
      (Unit ⊕ Unit ⊕ (Fin (R + 1) × Fin B_pos) ⊕ Fin R ⊕ Fin R) ⊕
      ((Fin T_buf × Fin B_pos) ⊕ (Fin T_buf × Fin B_pos) ⊕ (Fin T_buf × Fin B_pos) ⊕
        Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf) where
  toFun
    | .vFalse => Sum.inl (Sum.inl ())
    | .vTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .vPref i b => Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, b))))
    | .vLenZero x => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
    | .vLenPos x => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))
    | .vRem pos b => Sum.inr (Sum.inl (pos, b))
    | .vRemDec pos b => Sum.inr (Sum.inr (Sum.inl (pos, b)))
    | .vOffInc pos b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (pos, b))))
    | .vOffZero pos => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos))))
    | .vRemGt1 pos => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos)))))
    | .vCont pos => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos))))))
    | .vIsStart pos => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos)))))))
    | .vPosLt pos => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr pos)))))))
  invFun
    | Sum.inl (Sum.inl ()) => .vFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .vTrue
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl (i, b)))) => .vPref i b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) => .vLenZero x
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) => .vLenPos x
    | Sum.inr (Sum.inl (pos, b)) => .vRem pos b
    | Sum.inr (Sum.inr (Sum.inl (pos, b))) => .vRemDec pos b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (pos, b)))) => .vOffInc pos b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos)))) => .vOffZero pos
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos))))) => .vRemGt1 pos
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos)))))) => .vCont pos
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl pos))))))) => .vIsStart pos
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr pos))))))) => .vPosLt pos
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | ⟨i, b⟩ | x | x) | (⟨p, b⟩ | ⟨p, b⟩ | ⟨p, b⟩ | p | p | p | p | p) <;> rfl

private instance instFintypeRunVar (R T_buf B_pos : ℕ) : Fintype (RunVar R T_buf B_pos) :=
  Fintype.ofEquiv _ (runVarEquiv R T_buf B_pos).symm

private inductive RunMod (R T_buf B_pos : ℕ) : Type
  | mFalse
  | mTrue
  | mPrefZero (b : Fin B_pos)
  | mPrefAdd (x : Fin R)
  | mTotLe
  | mLenZero (x : Fin R)
  | mLenPos (x : Fin R)
  | mPosLt (pos : Fin T_buf)
  | mActEq (pos : Fin T_buf)
  | mZeroTag (pos : Fin T_buf)
  | mZeroOff (pos : Fin T_buf)
  | mZeroRem (pos : Fin T_buf)
  | mRemAdd (pos : Fin T_buf)
  | mOffAdd (pos : Fin T_buf)
  | mOffZero (pos : Fin T_buf)
  | mRemGt1 (pos : Fin T_buf)
  | mCont (pos : Fin T_buf)
  | mIsStart (pos : Fin T_buf)
  | mFirstStart
  | mStepTag (pos : Fin T_buf)
  | mStepOff (pos : Fin T_buf)
  | mStepRem (pos : Fin T_buf)
  | mStepNew (pos : Fin T_buf)
  | mLastEnd
  | mMatch
  deriving DecidableEq

private def runModEquiv (R T_buf B_pos : ℕ) :
    RunMod R T_buf B_pos ≃
      (Unit ⊕ Unit ⊕ Fin B_pos ⊕ Fin R ⊕ Unit ⊕ Fin R ⊕ Fin R ⊕ Unit ⊕ Unit ⊕ Unit) ⊕
      (Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕
       Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf ⊕ Fin T_buf) where
  toFun
    | .mFalse => Sum.inl (Sum.inl ())
    | .mTrue => Sum.inl (Sum.inr (Sum.inl ()))
    | .mPrefZero b => Sum.inl (Sum.inr (Sum.inr (Sum.inl b)))
    | .mPrefAdd x => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))
    | .mTotLe => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
    | .mLenZero x => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))
    | .mLenPos x => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))))
    | .mFirstStart => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))
    | .mLastEnd => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))))
    | .mMatch => Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))))))
    | .mPosLt p => Sum.inr (Sum.inl p)
    | .mActEq p => Sum.inr (Sum.inr (Sum.inl p))
    | .mZeroTag p => Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))
    | .mZeroOff p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))
    | .mZeroRem p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))
    | .mRemAdd p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))
    | .mOffAdd p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))
    | .mOffZero p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))
    | .mRemGt1 p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))))
    | .mCont p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))))
    | .mIsStart p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))))))
    | .mStepTag p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))))))
    | .mStepOff p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))))))))
    | .mStepRem p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))))))))
    | .mStepNew p => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))))))))))))
  invFun
    | Sum.inl (Sum.inl ()) => .mFalse
    | Sum.inl (Sum.inr (Sum.inl ())) => .mTrue
    | Sum.inl (Sum.inr (Sum.inr (Sum.inl b))) => .mPrefZero b
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))) => .mPrefAdd x
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => .mTotLe
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))) => .mLenZero x
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))))) => .mLenPos x
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))))) => .mFirstStart
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))))))) => .mLastEnd
    | Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))) => .mMatch
    | Sum.inr (Sum.inl p) => .mPosLt p
    | Sum.inr (Sum.inr (Sum.inl p)) => .mActEq p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => .mZeroTag p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => .mZeroOff p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) => .mZeroRem p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))) => .mRemAdd p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))) => .mOffAdd p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))) => .mOffZero p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))) => .mRemGt1 p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))))) => .mCont p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))))) => .mIsStart p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))))))) => .mStepTag p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))))))))))) => .mStepOff p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))))))))))))) => .mStepRem p
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))))))))))))) => .mStepNew p
  left_inv := fun x => by cases x <;> rfl
  right_inv := fun x => by
    rcases x with (⟨⟩ | ⟨⟩ | b | x | ⟨⟩ | x | x | ⟨⟩ | ⟨⟩ | ⟨⟩) |
      (p | p | p | p | p | p | p | p | p | p | p | p | p | p | p) <;> rfl

private instance instFintypeRunMod (R T_buf B_pos : ℕ) : Fintype (RunMod R T_buf B_pos) :=
  Fintype.ofEquiv _ (runModEquiv R T_buf B_pos).symm

/-- Helper: unique run owning position `pos < totLen`. -/
private lemma existsUnique_run_of_lt_totLen {R : ℕ} (len : Fin R → ℕ)
    (pos : ℕ) (hpos : pos < ∑ x : Fin R, len x) :
    ∃! x : Fin R,
      (∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < x.1), len x') ≤ pos ∧
      pos < (∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < x.1), len x') + len x := by
  let pref (k : ℕ) : ℕ := ∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < k), len x'
  have hpref_zero : pref 0 = 0 := by simp [pref]
  have hpref_R : pref R = ∑ x : Fin R, len x := by
    dsimp only [pref]; rw [Finset.filter_true_of_mem fun x _ => x.2]
  have hpref_succ : ∀ x : Fin R, pref (x.1 + 1) = pref x.1 + len x := by
    intro x; dsimp only [pref]
    have hEq : Finset.univ.filter (fun x' : Fin R => x'.1 < x.1 + 1) =
        insert x (Finset.univ.filter (fun x' : Fin R => x'.1 < x.1)) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h; by_cases he : y.1 = x.1
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      · rintro (rfl | h) <;> omega
    have hnot : x ∉ Finset.univ.filter (fun x' : Fin R => x'.1 < x.1) := by simp
    rw [hEq, Finset.sum_insert hnot, add_comm]
  have hpref_mono : ∀ a b : ℕ, a ≤ b → pref a ≤ pref b := fun a b hab =>
    Finset.sum_le_sum_of_subset fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hy).2 hab⟩
  -- Existence: minimal `k` with `pos < pref (k + 1)`
  have hex : ∃ x : Fin R, pref x.1 ≤ pos ∧ pos < pref x.1 + len x := by
    have hS : ∃ k, k ≤ R ∧ pos < pref k := ⟨R, le_rfl, hpref_R.symm ▸ hpos⟩
    let k := Nat.find hS
    have hk_spec := Nat.find_spec hS
    have hk_pos : 0 < k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have h2 : pos < pref k := hk_spec.2; rw [hk0, hpref_zero] at h2; omega
    let x : Fin R := ⟨k - 1, by omega⟩
    have hle : pref x.1 ≤ pos := by
      by_contra hgt
      have : Nat.find hS ≤ k - 1 := Nat.find_min' hS ⟨by omega, Nat.lt_of_not_le hgt⟩
      omega
    have hlt : pos < pref x.1 + len x := by
      rw [← hpref_succ x]; have : x.1 + 1 = k := by dsimp only [x]; omega
      rw [this]; exact hk_spec.2
    exact ⟨x, hle, hlt⟩
  obtain ⟨x, hx1, hx2⟩ := hex
  refine ⟨x, ⟨hx1, hx2⟩, fun y ⟨hy1, hy2⟩ => ?_⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · have h1 : pref (y.1 + 1) ≤ pref x.1 := hpref_mono _ _ (by simp only [Fin.lt_def] at hlt; omega)
    rw [hpref_succ y] at h1; dsimp only [pref] at h1 hx1 hx2; omega
  · exact heq
  · have h1 : pref (x.1 + 1) ≤ pref y.1 := hpref_mono _ _ (by simp only [Fin.lt_def] at hgt; omega)
    rw [hpref_succ x] at h1; dsimp only [pref] at h1 hx1 hx2; omega

private def runTotW (R T_buf B_pos W_tag : ℕ) : ℕ :=
  R * (B_pos + W_tag) + T_buf * (1 + W_tag + B_pos)

private def runLen {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (x : Fin R) : ℕ :=
  bitsToNat fun b : Fin B_pos =>
    input ⟨x.1 * (B_pos + W_tag) + b.1, by
      have h1 : (x.1 + 1) * (B_pos + W_tag) ≤ R * (B_pos + W_tag) :=
        Nat.mul_le_mul_right _ (by omega : x.1 + 1 ≤ R)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩

private def runTag {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (x : Fin R) (b : Fin W_tag) : Bool :=
  input ⟨x.1 * (B_pos + W_tag) + B_pos + b.1, by
    have h1 : (x.1 + 1) * (B_pos + W_tag) ≤ R * (B_pos + W_tag) :=
      Nat.mul_le_mul_right _ (by omega : x.1 + 1 ≤ R)
    rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩

private def runAct {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (pos : Fin T_buf) : Bool :=
  input ⟨R * (B_pos + W_tag) + pos.1 * (1 + W_tag + B_pos), by
    have h1 : (pos.1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
      Nat.mul_le_mul_right _ (by omega : pos.1 + 1 ≤ T_buf)
    rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩

private def runTagOut {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
  input ⟨R * (B_pos + W_tag) + pos.1 * (1 + W_tag + B_pos) + 1 + b.1, by
    have h1 : (pos.1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
      Nat.mul_le_mul_right _ (by omega : pos.1 + 1 ≤ T_buf)
    rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩

private def runOffOut {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (pos : Fin T_buf) : ℕ :=
  bitsToNat fun b : Fin B_pos =>
    input ⟨R * (B_pos + W_tag) + pos.1 * (1 + W_tag + B_pos) + 1 + W_tag + b.1, by
      have h1 : (pos.1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
        Nat.mul_le_mul_right _ (by omega : pos.1 + 1 ≤ T_buf)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩

private def runPrefAt {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (k : ℕ) : ℕ :=
  ∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < k), runLen input x'

private def runTotLen {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) : ℕ :=
  ∑ x : Fin R, runLen input x

private noncomputable def runRem0 {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (pos : Fin T_buf) : ℕ :=
  if hlt : pos.1 < runTotLen input then
    let x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose
    runPrefAt input x.1 + runLen input x - pos.1
  else 0

private noncomputable def runGood {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) : RunVar R T_buf B_pos → Bool
  | .vFalse => false
  | .vTrue => true
  | .vPref i b => Nat.testBit (runPrefAt input i.1) b.1
  | .vLenZero x => decide (runLen input x = 0)
  | .vLenPos x => decide (0 < runLen input x)
  | .vRem pos b => Nat.testBit (runRem0 input pos) b.1
  | .vRemDec pos b => Nat.testBit (runRem0 input pos - 1) b.1
  | .vOffInc pos b =>
      Nat.testBit (runOffOut input pos + (if pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos then 1 else 0)) b.1
  | .vOffZero pos => decide (runOffOut input pos = 0)
  | .vRemGt1 pos => decide (2 ≤ runRem0 input pos)
  | .vCont pos => decide (pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos)
  | .vIsStart pos => decide (pos.1 < runTotLen input ∧ runOffOut input pos = 0)
  | .vPosLt pos => decide (pos.1 < runTotLen input)

private def runSpecCond {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) : Prop :=
  runTotLen input ≤ T_buf ∧
  ∀ pos : Fin T_buf,
    if hlt : pos.1 < runTotLen input then
      runAct input pos = true ∧
      ∃ x : Fin R, runPrefAt input x.1 ≤ pos.1 ∧ pos.1 < runPrefAt input x.1 + runLen input x ∧
        runTagOut input pos = runTag input x ∧ runOffOut input pos = pos.1 - runPrefAt input x.1
    else
      runAct input pos = false ∧ (∀ b : Fin W_tag, runTagOut input pos b = false) ∧ runOffOut input pos = 0

private def runModSat {R T_buf B_pos W_tag : ℕ} (hTpos : 1 ≤ T_buf)
    (assign : RunVar R T_buf B_pos → Bool)
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) : RunMod R T_buf B_pos → Prop
  | .mFalse => assign .vFalse = false
  | .mTrue => assign .vTrue = true
  | .mPrefZero b => assign (.vPref ⟨0, by omega⟩ b) = false
  | .mPrefAdd x =>
      bitsToNat (fun b => assign (.vPref ⟨x.1, by omega⟩ b)) + runLen input x =
      bitsToNat (fun b => assign (.vPref ⟨x.1 + 1, by omega⟩ b))
  | .mTotLe => bitsToNat (fun b => assign (.vPref ⟨R, by omega⟩ b)) ≤ T_buf
  | .mLenZero x => assign (.vLenZero x) = decide (runLen input x = 0)
  | .mLenPos x => assign (.vLenPos x) = !assign (.vLenZero x)
  | .mPosLt pos =>
      assign (.vPosLt pos) = decide (pos.1 + 1 ≤ bitsToNat (fun b => assign (.vPref ⟨R, by omega⟩ b)))
  | .mActEq pos => runAct input pos = assign (.vPosLt pos)
  | .mZeroTag pos => runAct input pos = false → ∀ b : Fin W_tag, runTagOut input pos b = false
  | .mZeroOff pos => runAct input pos = false → runOffOut input pos = 0
  | .mZeroRem pos => runAct input pos = false → bitsToNat (fun b => assign (.vRem pos b)) = 0
  | .mRemAdd pos =>
      bitsToNat (fun b => assign (.vRemDec pos b)) + (if runAct input pos then 1 else 0) =
      bitsToNat (fun b => assign (.vRem pos b))
  | .mOffAdd pos =>
      runOffOut input pos + (if assign (.vCont pos) then 1 else 0) =
      bitsToNat (fun b => assign (.vOffInc pos b))
  | .mOffZero pos => assign (.vOffZero pos) = decide (runOffOut input pos = 0)
  | .mRemGt1 pos => assign (.vRemGt1 pos) = decide (1 ≤ bitsToNat (fun b => assign (.vRemDec pos b)))
  | .mCont pos => assign (.vCont pos) = (runAct input pos && assign (.vRemGt1 pos))
  | .mIsStart pos => assign (.vIsStart pos) = (runAct input pos && assign (.vOffZero pos))
  | .mFirstStart => runAct input ⟨0, hTpos⟩ = true → assign (.vIsStart ⟨0, hTpos⟩) = true
  | .mStepTag pos =>
      ∀ hp : pos.1 + 1 < T_buf, assign (.vCont pos) = true →
        runTagOut input pos = runTagOut input ⟨pos.1 + 1, hp⟩
  | .mStepOff pos =>
      ∀ hp : pos.1 + 1 < T_buf, assign (.vCont pos) = true →
        bitsToNat (fun b => assign (.vOffInc pos b)) = runOffOut input ⟨pos.1 + 1, hp⟩
  | .mStepRem pos =>
      ∀ hp : pos.1 + 1 < T_buf, assign (.vCont pos) = true →
        bitsToNat (fun b => assign (.vRemDec pos b)) =
        bitsToNat (fun b => assign (.vRem ⟨pos.1 + 1, hp⟩ b))
  | .mStepNew pos =>
      ∀ hp : pos.1 + 1 < T_buf,
        runAct input ⟨pos.1 + 1, hp⟩ = true ∧ assign (.vCont pos) = false →
          assign (.vIsStart ⟨pos.1 + 1, hp⟩) = true
  | .mLastEnd => runAct input ⟨T_buf - 1, by omega⟩ = true → assign (.vCont ⟨T_buf - 1, by omega⟩) = false
  | .mMatch =>
      (∀ i₁ i₂ : Fin R, assign (.vLenPos i₁) = true → assign (.vLenPos i₂) = true →
        bitsToNat (fun b => assign (.vPref ⟨i₁.1, by omega⟩ b)) =
          bitsToNat (fun b => assign (.vPref ⟨i₂.1, by omega⟩ b)) → i₁ = i₂) ∧
      (∀ p₁ p₂ : Fin T_buf, assign (.vIsStart p₁) = true → assign (.vIsStart p₂) = true →
        p₁.1 = p₂.1 → p₁ = p₂) ∧
      (∀ i : Fin R, assign (.vLenPos i) = true →
        ∃ pos : Fin T_buf, assign (.vIsStart pos) = true ∧
          pos.1 = bitsToNat (fun b => assign (.vPref ⟨i.1, by omega⟩ b)) ∧
          bitsToNat (fun b => assign (.vRem pos b)) = runLen input i ∧
          runTagOut input pos = runTag input i) ∧
      (∀ pos : Fin T_buf, assign (.vIsStart pos) = true →
        ∃ i : Fin R, assign (.vLenPos i) = true ∧
          bitsToNat (fun b => assign (.vPref ⟨i.1, by omega⟩ b)) = pos.1 ∧
          runLen input i = bitsToNat (fun b => assign (.vRem pos b)) ∧
          runTag input i = runTagOut input pos)

private lemma runPrefAt_zero {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) :
    runPrefAt input 0 = 0 := by
  simp [runPrefAt]

private lemma runPrefAt_R {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) :
    runPrefAt input R = runTotLen input := by
  unfold runPrefAt runTotLen; rw [Finset.filter_true_of_mem fun x _ => x.2]

private lemma runPrefAt_succ {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (x : Fin R) :
    runPrefAt input (x.1 + 1) = runPrefAt input x.1 + runLen input x := by
  unfold runPrefAt
  have hEqS : Finset.univ.filter (fun x' : Fin R => x'.1 < x.1 + 1) =
      insert x (Finset.univ.filter (fun x' : Fin R => x'.1 < x.1)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h; by_cases he : y.1 = x.1
      · exact Or.inl (Fin.ext he)
      · exact Or.inr (by omega)
    · rintro (rfl | h) <;> omega
  rw [hEqS, Finset.sum_insert (by simp), add_comm]

private lemma runPrefAt_mono {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) {a b : ℕ} (hab : a ≤ b) :
    runPrefAt input a ≤ runPrefAt input b :=
  Finset.sum_le_sum_of_subset fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hy).2 hab⟩

private lemma runPrefAt_le_tot {R T_buf B_pos W_tag : ℕ}
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) (k : Fin (R + 1)) :
    runPrefAt input k.1 ≤ runTotLen input := by
  rw [← runPrefAt_R]; exact runPrefAt_mono input (by omega)

/-- Pure combinatorial equivalence for `runExpandFun`: module predicates hold iff `assign = runGood ∧ runSpecCond`. -/
private lemma runExpand_comb_iff {R T_buf B_pos W_tag : ℕ}
    (hTpos : 1 ≤ T_buf) (hTB : T_buf < 2 ^ B_pos)
    (assign : RunVar R T_buf B_pos → Bool)
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) :
    (∀ m : RunMod R T_buf B_pos, runModSat hTpos assign input m) ↔
    (assign = runGood input ∧ runSpecCond input) := by
  constructor
  · intro hall
    have hF : assign .vFalse = false := hall .mFalse
    have hT : assign .vTrue = true := hall .mTrue
    have hPrefEq : ∀ i : Fin (R + 1),
        bitsToNat (fun b : Fin B_pos => assign (.vPref i b)) = runPrefAt input i.1 := by
      intro ⟨iv, hiv⟩
      induction iv with
      | zero =>
        rw [runPrefAt_zero, bitsToNat_eq_zero_iff]
        intro b; exact hall (.mPrefZero b)
      | succ k ih =>
        let x : Fin R := ⟨k, by omega⟩
        have hadd : bitsToNat (fun b => assign (.vPref ⟨k, by omega⟩ b)) + runLen input x =
            bitsToNat (fun b => assign (.vPref ⟨k + 1, hiv⟩ b)) := hall (.mPrefAdd x)
        rw [← hadd, ih (by omega)]
        exact (runPrefAt_succ input x).symm
    have hTotLe : runTotLen input ≤ T_buf := by
      have h1 := hall .mTotLe; dsimp only [runModSat] at h1
      rw [hPrefEq ⟨R, by omega⟩, runPrefAt_R] at h1; exact h1
    have hLenZ : ∀ x : Fin R, assign (.vLenZero x) = decide (runLen input x = 0) :=
      fun x => hall (.mLenZero x)
    have hLenP : ∀ x : Fin R, assign (.vLenPos x) = decide (0 < runLen input x) := fun x => by
      have h1 := hall (.mLenPos x); dsimp only [runModSat] at h1
      rw [hLenZ x] at h1; rw [h1, Bool.eq_iff_iff]; simp
    have hPosLt : ∀ pos : Fin T_buf, assign (.vPosLt pos) = decide (pos.1 < runTotLen input) := fun pos => by
      have h1 := hall (.mPosLt pos); dsimp only [runModSat] at h1
      rw [hPrefEq ⟨R, by omega⟩, runPrefAt_R] at h1
      rw [h1, Bool.eq_iff_iff]; simp
    have hActEq : ∀ pos : Fin T_buf, runAct input pos = decide (pos.1 < runTotLen input) := fun pos => by
      rw [hall (.mActEq pos), hPosLt pos]
    have hOffZero : ∀ pos : Fin T_buf, assign (.vOffZero pos) = decide (runOffOut input pos = 0) :=
      fun pos => hall (.mOffZero pos)
    have hMatchOk : ∀ pos : Fin T_buf, assign (.vIsStart pos) = true →
        ∃ x : Fin R, 0 < runLen input x ∧ runPrefAt input x.1 = pos.1 ∧
          bitsToNat (fun b => assign (.vRem pos b)) = runLen input x ∧
          runTagOut input pos = runTag input x := by
      intro pos hst
      obtain ⟨x, hxPos, hxKey, hxLen, hxTag⟩ := (hall .mMatch).2.2.2 pos hst
      rw [hLenP x] at hxPos; rw [hPrefEq ⟨x.1, by omega⟩] at hxKey
      exact ⟨x, of_decide_eq_true hxPos, hxKey, hxLen.symm, hxTag.symm⟩
    have hActiveInd : ∀ pos : Fin T_buf, pos.1 < runTotLen input →
        ∃ x : Fin R, runPrefAt input x.1 ≤ pos.1 ∧ pos.1 < runPrefAt input x.1 + runLen input x ∧
          runTagOut input pos = runTag input x ∧ runOffOut input pos = pos.1 - runPrefAt input x.1 ∧
          bitsToNat (fun b => assign (.vRem pos b)) = runPrefAt input x.1 + runLen input x - pos.1 := by
      intro ⟨pv, hpv⟩ hlt
      induction pv with
      | zero =>
        have hact0 : runAct input ⟨0, hpv⟩ = true := by rw [hActEq]; exact decide_eq_true hlt
        have hfs : assign (.vIsStart ⟨0, hpv⟩) = true := hall .mFirstStart hact0
        obtain ⟨x, hlenx, hpx, hremx, htagx⟩ := hMatchOk ⟨0, hpv⟩ hfs
        have hoff0 : runOffOut input ⟨0, hpv⟩ = 0 := by
          have hs := hall (.mIsStart ⟨0, hpv⟩); dsimp only [runModSat] at hs
          rw [hfs, hact0, Bool.true_and, hOffZero] at hs
          exact of_decide_eq_true hs.symm
        dsimp only at hpx ⊢
        refine ⟨x, by omega, by omega, htagx, by omega, by omega⟩
      | succ k ih =>
        let pPrev : Fin T_buf := ⟨k, by omega⟩
        let pCur : Fin T_buf := ⟨k + 1, hpv⟩
        dsimp only at hlt
        obtain ⟨xP, hxP1, hxP2, htagP, hoffP, hremP⟩ := ih (by omega) (by dsimp only; omega)
        dsimp only at hxP1 hxP2 hoffP hremP
        have hactP : runAct input pPrev = true := by
          rw [hActEq]; exact decide_eq_true (by dsimp only [pPrev]; omega)
        have hactC : runAct input pCur = true := by
          rw [hActEq]; exact decide_eq_true (by dsimp only [pCur]; omega)
        have hremDecP : bitsToNat (fun b => assign (.vRemDec pPrev b)) =
            runPrefAt input xP.1 + runLen input xP - k - 1 := by
          have h1 := hall (.mRemAdd pPrev); dsimp only [runModSat] at h1
          rw [hactP] at h1; dsimp only [pPrev] at h1 ⊢
          rw [hremP] at h1; simp only [↓reduceIte] at h1; omega
        have hcontP : assign (.vCont pPrev) = decide (k + 1 < runPrefAt input xP.1 + runLen input xP) := by
          have hc := hall (.mCont pPrev); dsimp only [runModSat] at hc
          have hg := hall (.mRemGt1 pPrev); dsimp only [runModSat] at hg
          rw [hc, hactP, Bool.true_and, hg, hremDecP, Bool.eq_iff_iff]
          simp only [decide_eq_true_eq]; omega
        by_cases hsame : k + 1 < runPrefAt input xP.1 + runLen input xP
        · have hcT : assign (.vCont pPrev) = true := by rw [hcontP]; exact decide_eq_true hsame
          have htagC : runTagOut input pCur = runTag input xP :=
            ((hall (.mStepTag pPrev) hpv hcT).symm).trans htagP
          have hoffC : runOffOut input pCur = k + 1 - runPrefAt input xP.1 := by
            have h1 := hall (.mStepOff pPrev) hpv hcT
            have h2 := hall (.mOffAdd pPrev); dsimp only [runModSat] at h2
            rw [hcT] at h2; dsimp only [pPrev, pCur] at h1 h2 ⊢
            rw [hoffP] at h2; simp only [↓reduceIte] at h2; omega
          have hremC : bitsToNat (fun b => assign (.vRem pCur b)) =
              runPrefAt input xP.1 + runLen input xP - (k + 1) := by
            have h1 := hall (.mStepRem pPrev) hpv hcT
            dsimp only [pPrev, pCur] at h1 hremDecP ⊢; omega
          exact ⟨xP, by dsimp only; omega, by dsimp only; omega, htagC, by dsimp only; exact hoffC, by dsimp only; exact hremC⟩
        · have hcF : assign (.vCont pPrev) = false := by rw [hcontP]; exact decide_eq_false hsame
          have hstC : assign (.vIsStart pCur) = true := hall (.mStepNew pPrev) hpv ⟨hactC, hcF⟩
          obtain ⟨x, hlenx, hpx, hremx, htagx⟩ := hMatchOk pCur hstC
          have hoffC : runOffOut input pCur = 0 := by
            have hs := hall (.mIsStart pCur); dsimp only [runModSat] at hs
            rw [hstC, hactC, Bool.true_and, hOffZero] at hs
            exact of_decide_eq_true hs.symm
          dsimp only [pCur] at hpx hremx htagx hoffC ⊢
          refine ⟨x, by omega, by omega, htagx, by omega, by omega⟩
    have hRun : runSpecCond input := by
      refine ⟨hTotLe, fun pos => ?_⟩
      by_cases hlt : pos.1 < runTotLen input
      · rw [dif_pos hlt]
        obtain ⟨x, hx1, hx2, htag, hoff, _⟩ := hActiveInd pos hlt
        exact ⟨by rw [hActEq]; exact decide_eq_true hlt, x, hx1, hx2, htag, hoff⟩
      · rw [dif_neg hlt]
        have hactF : runAct input pos = false := by rw [hActEq]; exact decide_eq_false hlt
        exact ⟨hactF, hall (.mZeroTag pos) hactF, hall (.mZeroOff pos) hactF⟩
    have hRemVal : ∀ pos : Fin T_buf,
        bitsToNat (fun b => assign (.vRem pos b)) = runRem0 input pos := by
      intro pos; unfold runRem0
      by_cases hlt : pos.1 < runTotLen input
      · rw [dif_pos hlt]
        obtain ⟨x, hx1, hx2, _, _, hremx⟩ := hActiveInd pos hlt
        have huniq := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose_spec
        have hxe : x = (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose :=
          huniq.2 x ⟨hx1, hx2⟩
        rw [hremx, hxe]
      · rw [dif_neg hlt]
        have hactF : runAct input pos = false := by rw [hActEq]; exact decide_eq_false hlt
        exact hall (.mZeroRem pos) hactF
    have hRemLt : ∀ pos : Fin T_buf, runRem0 input pos < 2 ^ B_pos := fun pos => by
      rw [← hRemVal pos]; exact bitsToNat_lt _
    have hRemDecVal : ∀ pos : Fin T_buf,
        bitsToNat (fun b => assign (.vRemDec pos b)) = runRem0 input pos - 1 := by
      intro pos
      have h1 := hall (.mRemAdd pos); dsimp only [runModSat] at h1
      rw [hRemVal pos, hActEq pos] at h1
      by_cases hlt : pos.1 < runTotLen input
      · simp only [decide_eq_true hlt, ↓reduceIte] at h1; omega
      · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero] at h1
        have hr0 : runRem0 input pos = 0 := by unfold runRem0; rw [dif_neg hlt]
        omega
    have hRemGt1Val : ∀ pos : Fin T_buf, assign (.vRemGt1 pos) = decide (2 ≤ runRem0 input pos) := by
      intro pos
      have h1 := hall (.mRemGt1 pos); dsimp only [runModSat] at h1
      rw [h1, hRemDecVal pos, Bool.eq_iff_iff]; simp; omega
    have hContVal : ∀ pos : Fin T_buf,
        assign (.vCont pos) = decide (pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos) := by
      intro pos
      have h1 := hall (.mCont pos); dsimp only [runModSat] at h1
      rw [h1, hActEq pos, hRemGt1Val pos, Bool.eq_iff_iff]; simp
    have hAssEq : assign = runGood input := by
      funext u; cases u with
      | vFalse => exact hF
      | vTrue => exact hT
      | vPref i b =>
        have hiLt : runPrefAt input i.1 < 2 ^ B_pos :=
          lt_of_le_of_lt (le_trans (runPrefAt_le_tot input i) hTotLe) hTB
        exact congrFun (bitsToNat_injective ((hPrefEq i).trans (bitsToNat_natToBits hiLt).symm)) b
      | vLenZero x => exact hLenZ x
      | vLenPos x => exact hLenP x
      | vRem pos b =>
        exact congrFun (bitsToNat_injective ((hRemVal pos).trans (bitsToNat_natToBits (hRemLt pos)).symm)) b
      | vRemDec pos b =>
        have hlt : runRem0 input pos - 1 < 2 ^ B_pos := lt_of_le_of_lt (Nat.sub_le _ _) (hRemLt pos)
        exact congrFun (bitsToNat_injective ((hRemDecVal pos).trans (bitsToNat_natToBits hlt).symm)) b
      | vOffInc pos b =>
        have hsum := hall (.mOffAdd pos); dsimp only [runModSat] at hsum
        rw [hContVal pos] at hsum
        have heq1 : (if decide (pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos) then 1 else 0) =
            (if pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos then 1 else 0) := by simp
        rw [heq1] at hsum
        have hlt : runOffOut input pos + (if pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos then 1 else 0) < 2 ^ B_pos := by
          rw [hsum]; exact bitsToNat_lt _
        exact congrFun (bitsToNat_injective (hsum.symm.trans (bitsToNat_natToBits hlt).symm)) b
      | vOffZero pos => exact hOffZero pos
      | vRemGt1 pos => exact hRemGt1Val pos
      | vCont pos => exact hContVal pos
      | vIsStart pos =>
        have h1 := hall (.mIsStart pos); dsimp only [runModSat] at h1
        rw [h1, hActEq pos, hOffZero pos, Bool.eq_iff_iff]; simp [runGood]
      | vPosLt pos => exact hPosLt pos
    exact ⟨hAssEq, hRun⟩
  · rintro ⟨rfl, hTotLe, hRun⟩ m
    have hPrefLt : ∀ i : Fin (R + 1), runPrefAt input i.1 < 2 ^ B_pos := fun i =>
      lt_of_le_of_lt (le_trans (runPrefAt_le_tot input i) hTotLe) hTB
    have hActG : ∀ pos : Fin T_buf, runAct input pos = decide (pos.1 < runTotLen input) := by
      intro pos; have hp := hRun pos
      by_cases hlt : pos.1 < runTotLen input
      · rw [dif_pos hlt] at hp; rw [hp.1]; exact (decide_eq_true hlt).symm
      · rw [dif_neg hlt] at hp; rw [hp.1]; exact (decide_eq_false hlt).symm
    have hRunInfo : ∀ pos : Fin T_buf, ∀ hlt : pos.1 < runTotLen input,
        let x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose
        runPrefAt input x.1 ≤ pos.1 ∧ pos.1 < runPrefAt input x.1 + runLen input x ∧
        runTagOut input pos = runTag input x ∧ runOffOut input pos = pos.1 - runPrefAt input x.1 ∧
        runRem0 input pos = runPrefAt input x.1 + runLen input x - pos.1 ∧
        1 ≤ runRem0 input pos ∧ runRem0 input pos ≤ T_buf := by
      intro pos hlt
      set x0 := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose
      have hspec := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose_spec
      have hp := hRun pos; rw [dif_pos hlt] at hp
      obtain ⟨_, x', hx1', hx2', htag', hoff'⟩ := hp
      have hxe : x' = x0 := hspec.2 x' ⟨hx1', hx2'⟩
      rw [hxe] at hx1' hx2' htag' hoff'
      have hrem : runRem0 input pos = runPrefAt input x0.1 + runLen input x0 - pos.1 := by
        unfold runRem0; rw [dif_pos hlt]
      have hleT : runPrefAt input x0.1 + runLen input x0 ≤ runTotLen input := by
        rw [← runPrefAt_succ]; exact runPrefAt_le_tot input ⟨x0.1 + 1, by omega⟩
      refine ⟨hx1', hx2', htag', hoff', hrem, by omega, by omega⟩
    have hRemLtG : ∀ pos : Fin T_buf, runRem0 input pos < 2 ^ B_pos := by
      intro pos; by_cases hlt : pos.1 < runTotLen input
      · exact lt_of_le_of_lt (hRunInfo pos hlt).2.2.2.2.2.2 hTB
      · unfold runRem0; rw [dif_neg hlt]; exact Nat.two_pow_pos _
    cases m with
    | mFalse => rfl
    | mTrue => rfl
    | mPrefZero b => dsimp only [runModSat, runGood]; rw [runPrefAt_zero]; simp
    | mPrefAdd x =>
      dsimp only [runModSat, runGood]
      rw [bitsToNat_natToBits (hPrefLt ⟨x.1, by omega⟩),
          bitsToNat_natToBits (hPrefLt ⟨x.1 + 1, by omega⟩), runPrefAt_succ]
    | mTotLe =>
      dsimp only [runModSat, runGood]
      rw [bitsToNat_natToBits (hPrefLt ⟨R, by omega⟩), runPrefAt_R]; exact hTotLe
    | mLenZero x => rfl
    | mLenPos x => dsimp only [runModSat, runGood]; rw [Bool.eq_iff_iff]; simp; omega
    | mPosLt pos =>
      dsimp only [runModSat]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      dsimp only [runGood]
      rw [decide_eq_true_eq, bitsToNat_natToBits (hPrefLt ⟨R, by omega⟩), runPrefAt_R]; omega
    | mActEq pos => exact hActG pos
    | mZeroTag pos =>
      intro hactF b
      have hnot : ¬ pos.1 < runTotLen input := by
        rw [hActG pos] at hactF; exact of_decide_eq_false hactF
      have hp := hRun pos; rw [dif_neg hnot] at hp; exact hp.2.1 b
    | mZeroOff pos =>
      intro hactF
      have hnot : ¬ pos.1 < runTotLen input := by
        rw [hActG pos] at hactF; exact of_decide_eq_false hactF
      have hp := hRun pos; rw [dif_neg hnot] at hp; exact hp.2.2
    | mZeroRem pos =>
      intro hactF
      have hnot : ¬ pos.1 < runTotLen input := by
        rw [hActG pos] at hactF; exact of_decide_eq_false hactF
      dsimp only [runGood]; rw [bitsToNat_natToBits (hRemLtG pos)]
      unfold runRem0; rw [dif_neg hnot]
    | mRemAdd pos =>
      dsimp only [runModSat, runGood]
      have hlt1 : runRem0 input pos - 1 < 2 ^ B_pos := lt_of_le_of_lt (Nat.sub_le _ _) (hRemLtG pos)
      rw [bitsToNat_natToBits hlt1, bitsToNat_natToBits (hRemLtG pos), hActG pos]
      by_cases hlt : pos.1 < runTotLen input
      · have hge := (hRunInfo pos hlt).2.2.2.2.2.1
        simp only [decide_eq_true hlt, ↓reduceIte]; omega
      · have hr0 : runRem0 input pos = 0 := by unfold runRem0; rw [dif_neg hlt]
        simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, hr0]
    | mOffAdd pos =>
      dsimp only [runModSat, runGood]
      have hlt : runOffOut input pos + (if pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos then 1 else 0) < 2 ^ B_pos := by
        by_cases hc : pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos
        · obtain ⟨hx1, hx2, _, hoff, _, _, _⟩ := hRunInfo pos hc.1
          rw [if_pos hc]; have := pos.2; omega
        · rw [if_neg hc, add_zero]; exact bitsToNat_lt _
      rw [bitsToNat_natToBits hlt]; simp
    | mOffZero pos => rfl
    | mRemGt1 pos =>
      dsimp only [runModSat]
      have hlt1 : runRem0 input pos - 1 < 2 ^ B_pos := lt_of_le_of_lt (Nat.sub_le _ _) (hRemLtG pos)
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      dsimp only [runGood]
      rw [decide_eq_true_eq, bitsToNat_natToBits hlt1]; omega
    | mCont pos =>
      dsimp only [runModSat, runGood]; rw [hActG pos, Bool.eq_iff_iff]; simp
    | mIsStart pos =>
      dsimp only [runModSat, runGood]; rw [hActG pos, Bool.eq_iff_iff]; simp
    | mFirstStart =>
      intro hact0
      have hlt : 0 < runTotLen input := by
        have ha := hActG ⟨0, hTpos⟩; rw [hact0] at ha; exact of_decide_eq_true ha.symm
      obtain ⟨hx1, _, _, hoff, _, _, _⟩ := hRunInfo ⟨0, hTpos⟩ hlt
      dsimp only [runGood] at *; rw [decide_eq_true_eq]; exact ⟨hlt, by omega⟩
    | mStepTag pos =>
      intro hp hc; dsimp only [runGood] at hc; rw [decide_eq_true_eq] at hc
      obtain ⟨hx1, hx2, htag, _, hrem, _, _⟩ := hRunInfo pos hc.1
      set x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hc.1).choose
      have hleT : runPrefAt input x.1 + runLen input x ≤ runTotLen input := by
        rw [← runPrefAt_succ]; exact runPrefAt_le_tot input ⟨x.1 + 1, by omega⟩
      have hlt' : pos.1 + 1 < runTotLen input := by omega
      let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
      have huniq' := (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose_spec
      have hxe : x = (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose :=
        huniq'.2 x ⟨by change runPrefAt input x.1 ≤ pos'.1; dsimp only [pos']; omega,
                    by change pos'.1 < runPrefAt input x.1 + runLen input x; dsimp only [pos']; omega⟩
      have htag' := (hRunInfo pos' hlt').2.2.1; rw [← hxe] at htag'
      exact htag.trans htag'.symm
    | mStepOff pos =>
      intro hp hc; dsimp only [runGood] at hc ⊢; rw [decide_eq_true_eq] at hc
      obtain ⟨hx1, hx2, _, hoff, hrem, _, _⟩ := hRunInfo pos hc.1
      set x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hc.1).choose
      have hleT : runPrefAt input x.1 + runLen input x ≤ runTotLen input := by
        rw [← runPrefAt_succ]; exact runPrefAt_le_tot input ⟨x.1 + 1, by omega⟩
      have hlt' : pos.1 + 1 < runTotLen input := by omega
      let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
      have huniq' := (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose_spec
      have hxe : x = (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose :=
        huniq'.2 x ⟨by change runPrefAt input x.1 ≤ pos'.1; dsimp only [pos']; omega,
                    by change pos'.1 < runPrefAt input x.1 + runLen input x; dsimp only [pos']; omega⟩
      have hoff' := (hRunInfo pos' hlt').2.2.2.1; rw [← hxe] at hoff'
      have hltB : runOffOut input pos + (if pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos then 1 else 0) < 2 ^ B_pos := by
        rw [if_pos hc]; have := pos.2; omega
      rw [bitsToNat_natToBits hltB, if_pos hc]
      dsimp only [pos'] at hoff' ⊢; omega
    | mStepRem pos =>
      intro hp hc; dsimp only [runGood] at hc ⊢; rw [decide_eq_true_eq] at hc
      obtain ⟨hx1, hx2, _, _, hrem, _, _⟩ := hRunInfo pos hc.1
      set x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hc.1).choose
      have hleT : runPrefAt input x.1 + runLen input x ≤ runTotLen input := by
        rw [← runPrefAt_succ]; exact runPrefAt_le_tot input ⟨x.1 + 1, by omega⟩
      have hlt' : pos.1 + 1 < runTotLen input := by omega
      let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
      have huniq' := (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose_spec
      have hxe : x = (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose :=
        huniq'.2 x ⟨by change runPrefAt input x.1 ≤ pos'.1; dsimp only [pos']; omega,
                    by change pos'.1 < runPrefAt input x.1 + runLen input x; dsimp only [pos']; omega⟩
      have hrem' := (hRunInfo pos' hlt').2.2.2.2.1; rw [← hxe] at hrem'
      have hlt1 : runRem0 input pos - 1 < 2 ^ B_pos := lt_of_le_of_lt (Nat.sub_le _ _) (hRemLtG pos)
      rw [bitsToNat_natToBits hlt1, bitsToNat_natToBits (hRemLtG pos')]
      dsimp only [pos'] at hrem' ⊢; omega
    | mStepNew pos =>
      intro hp ⟨hact', hcontF⟩
      dsimp only [runGood] at hcontF ⊢
      let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
      have hlt' : pos'.1 < runTotLen input := by
        have ha := hActG pos'; rw [hact'] at ha; exact of_decide_eq_true ha.symm
      have hlt : pos.1 < runTotLen input := by dsimp only [pos'] at hlt'; omega
      have hnot2 : ¬ (pos.1 < runTotLen input ∧ 2 ≤ runRem0 input pos) := of_decide_eq_false hcontF
      obtain ⟨hx1, hx2, _, _, hrem, hge1, _⟩ := hRunInfo pos hlt
      set x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hlt).choose
      obtain ⟨hx1', hx2', _, hoff', _, _, _⟩ := hRunInfo pos' hlt'
      set x' := (existsUnique_run_of_lt_totLen (runLen input) pos'.1 hlt').choose
      have hgt : x.1 < x'.1 := by
        by_contra hle; have hle' : x'.1 ≤ x.1 := Nat.le_of_not_lt hle
        by_cases he : x' = x
        · rw [he] at hx2'; dsimp only [pos'] at hx2'; omega
        · have h1 : runPrefAt input (x'.1 + 1) ≤ runPrefAt input x.1 :=
            runPrefAt_mono input (by have : x'.1 ≠ x.1 := fun h => he (Fin.ext h); omega)
          rw [runPrefAt_succ input x'] at h1; dsimp only [pos'] at hx2'; omega
      have hpx' : pos.1 + 1 ≤ runPrefAt input x'.1 := by
        have h1 : runPrefAt input (x.1 + 1) ≤ runPrefAt input x'.1 := runPrefAt_mono input (by omega)
        rw [runPrefAt_succ input x] at h1; omega
      rw [decide_eq_true_eq]; exact ⟨hlt', by dsimp only [pos'] at hx1' hoff' ⊢; omega⟩
    | mLastEnd =>
      intro hactL; dsimp only [runGood]
      let pL : Fin T_buf := ⟨T_buf - 1, by omega⟩
      have hltL : pL.1 < runTotLen input := by
        have ha := hActG pL; rw [hactL] at ha; exact of_decide_eq_true ha.symm
      have htotEq : runTotLen input = T_buf := by dsimp only [pL] at hltL; omega
      obtain ⟨hx1, hx2, _, _, hrem, _, _⟩ := hRunInfo pL hltL
      set x := (existsUnique_run_of_lt_totLen (runLen input) pL.1 hltL).choose
      have hleT : runPrefAt input x.1 + runLen input x ≤ runTotLen input := by
        rw [← runPrefAt_succ input x]; exact runPrefAt_le_tot input ⟨x.1 + 1, by omega⟩
      rw [decide_eq_false_iff_not]; dsimp only [pL] at hrem ⊢; omega
    | mMatch =>
      dsimp only [runModSat, runGood]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ h1 h2 hkeq
        rw [bitsToNat_natToBits (hPrefLt ⟨i₁.1, by omega⟩),
            bitsToNat_natToBits (hPrefLt ⟨i₂.1, by omega⟩)] at hkeq
        dsimp only at hkeq
        have hp1 : 0 < runLen input i₁ := of_decide_eq_true h1
        have hp2 : 0 < runLen input i₂ := of_decide_eq_true h2
        rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
        · have hle : runPrefAt input (i₁.1 + 1) ≤ runPrefAt input i₂.1 :=
            runPrefAt_mono input (by simp only [Fin.lt_def] at hlt; omega)
          rw [runPrefAt_succ input i₁] at hle; omega
        · exact heq
        · have hle : runPrefAt input (i₂.1 + 1) ≤ runPrefAt input i₁.1 :=
            runPrefAt_mono input (by simp only [Fin.lt_def] at hgt; omega)
          rw [runPrefAt_succ input i₂] at hle; omega
      · intro p₁ p₂ _ _ hp; exact Fin.ext hp
      · intro i hi
        have hli : 0 < runLen input i := of_decide_eq_true hi
        have hltTot : runPrefAt input i.1 < runTotLen input := by
          have h1 := runPrefAt_le_tot input ⟨i.1 + 1, by omega⟩
          dsimp only at h1; rw [runPrefAt_succ input i] at h1; omega
        have hltT : runPrefAt input i.1 < T_buf := lt_of_lt_of_le hltTot hTotLe
        let pos : Fin T_buf := ⟨runPrefAt input i.1, hltT⟩
        have huniq := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hltTot).choose_spec
        have hxe : i = (existsUnique_run_of_lt_totLen (runLen input) pos.1 hltTot).choose :=
          huniq.2 i ⟨by change runPrefAt input i.1 ≤ pos.1; dsimp only [pos]; omega,
                     by change pos.1 < runPrefAt input i.1 + runLen input i; dsimp only [pos]; omega⟩
        obtain ⟨_, _, htag, hoff, hrem, _, _⟩ := hRunInfo pos hltTot
        rw [← hxe] at htag hoff hrem
        refine ⟨pos, ?_, ?_, ?_, htag⟩
        · rw [decide_eq_true_eq]; exact ⟨hltTot, by dsimp only [pos] at hoff ⊢; omega⟩
        · rw [bitsToNat_natToBits (hPrefLt ⟨i.1, by omega⟩)]
        · rw [bitsToNat_natToBits (hRemLtG pos), hrem]; dsimp only [pos]; omega
      · intro pos hst
        rw [decide_eq_true_eq] at hst
        obtain ⟨hTot, hOff⟩ := hst
        obtain ⟨hx1, hx2, htag, hoff, hrem, _, _⟩ := hRunInfo pos hTot
        set x := (existsUnique_run_of_lt_totLen (runLen input) pos.1 hTot).choose
        refine ⟨x, ?_, ?_, ?_, htag.symm⟩
        · rw [decide_eq_true_eq]; omega
        · rw [bitsToNat_natToBits (hPrefLt ⟨x.1, by omega⟩)]; dsimp only; omega
        · rw [bitsToNat_natToBits (hRemLtG pos)]; omega

private def runArity (R T_buf B_pos W_tag : ℕ) : RunMod R T_buf B_pos → ℕ
  | .mFalse => 1
  | .mTrue => 1
  | .mPrefZero _ => 1
  | .mPrefAdd _ => 3 * B_pos
  | .mTotLe => 2 * B_pos + 1
  | .mLenZero _ => B_pos + 1
  | .mLenPos _ => 2
  | .mPosLt _ => 2 * B_pos + 1
  | .mActEq _ => 2
  | .mZeroTag _ => 1 + W_tag
  | .mZeroOff _ => 1 + B_pos
  | .mZeroRem _ => 1 + B_pos
  | .mRemAdd _ => 3 * B_pos
  | .mOffAdd _ => 3 * B_pos
  | .mOffZero _ => B_pos + 1
  | .mRemGt1 _ => 2 * B_pos + 1
  | .mCont _ => 3
  | .mIsStart _ => 3
  | .mFirstStart => 2
  | .mStepTag _ => 1 + 2 * W_tag
  | .mStepOff _ => 1 + 2 * B_pos
  | .mStepRem _ => 1 + 2 * B_pos
  | .mStepNew _ => 3
  | .mLastEnd => 2
  | .mMatch => (R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))

private def runWire (R T_buf B_pos W_tag : ℕ) (hTpos : 1 ≤ T_buf) :
    ∀ m : RunMod R T_buf B_pos, Fin (runArity R T_buf B_pos W_tag m) →
      RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
  let constBit (n : ℕ) (b : Fin B_pos) : RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
    if Nat.testBit n b.1 then Sum.inl .vTrue else Sum.inl .vFalse
  let lenWire (x : Fin R) (b : Fin B_pos) : RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
    Sum.inr ⟨x.1 * (B_pos + W_tag) + b.1, by
      have h1 : (x.1 + 1) * (B_pos + W_tag) ≤ R * (B_pos + W_tag) :=
        Nat.mul_le_mul_right _ (by omega : x.1 + 1 ≤ R)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩
  let tagWire (x : Fin R) (b : Fin W_tag) : RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
    Sum.inr ⟨x.1 * (B_pos + W_tag) + B_pos + b.1, by
      have h1 : (x.1 + 1) * (B_pos + W_tag) ≤ R * (B_pos + W_tag) :=
        Nat.mul_le_mul_right _ (by omega : x.1 + 1 ≤ R)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩
  let actWire (pos : Fin T_buf) : RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
    Sum.inr ⟨R * (B_pos + W_tag) + pos.1 * (1 + W_tag + B_pos), by
      have h1 : (pos.1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
        Nat.mul_le_mul_right _ (by omega : pos.1 + 1 ≤ T_buf)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩
  let tagOutWire (pos : Fin T_buf) (b : Fin W_tag) : RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
    Sum.inr ⟨R * (B_pos + W_tag) + pos.1 * (1 + W_tag + B_pos) + 1 + b.1, by
      have h1 : (pos.1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
        Nat.mul_le_mul_right _ (by omega : pos.1 + 1 ≤ T_buf)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩
  let offOutWire (pos : Fin T_buf) (b : Fin B_pos) : RunVar R T_buf B_pos ⊕ Fin (runTotW R T_buf B_pos W_tag) :=
    Sum.inr ⟨R * (B_pos + W_tag) + pos.1 * (1 + W_tag + B_pos) + 1 + W_tag + b.1, by
      have h1 : (pos.1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
        Nat.mul_le_mul_right _ (by omega : pos.1 + 1 ≤ T_buf)
      rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩
  fun m => match m with
  | .mFalse => fun _ => Sum.inl .vFalse
  | .mTrue => fun _ => Sum.inl .vTrue
  | .mPrefZero b => fun _ => Sum.inl (.vPref ⟨0, by omega⟩ b)
  | .mPrefAdd x => fun q =>
      if h1 : q.1 < B_pos then Sum.inl (.vPref ⟨x.1, by omega⟩ ⟨q.1, h1⟩)
      else if h2 : q.1 < 2 * B_pos then lenWire x ⟨q.1 - B_pos, by omega⟩
      else Sum.inl (.vPref ⟨x.1 + 1, by omega⟩ ⟨q.1 - 2 * B_pos, by
        have hq : q.1 < 3 * B_pos := q.2; omega⟩)
  | .mTotLe => fun q =>
      if h1 : q.1 < B_pos then Sum.inl (.vPref ⟨R, by omega⟩ ⟨q.1, h1⟩)
      else if h2 : q.1 < 2 * B_pos then constBit T_buf ⟨q.1 - B_pos, by omega⟩
      else Sum.inl .vTrue
  | .mLenZero x => fun q =>
      if h1 : q.1 < B_pos then lenWire x ⟨q.1, h1⟩ else Sum.inl (.vLenZero x)
  | .mLenPos x => fun q =>
      if q.1 = 0 then Sum.inl (.vLenZero x) else Sum.inl (.vLenPos x)
  | .mPosLt pos => fun q =>
      if h1 : q.1 < B_pos then constBit (pos.1 + 1) ⟨q.1, h1⟩
      else if h2 : q.1 < 2 * B_pos then Sum.inl (.vPref ⟨R, by omega⟩ ⟨q.1 - B_pos, by omega⟩)
      else Sum.inl (.vPosLt pos)
  | .mActEq pos => fun q =>
      if q.1 = 0 then actWire pos else Sum.inl (.vPosLt pos)
  | .mZeroTag pos => fun q =>
      if hq0 : q.1 = 0 then actWire pos
      else tagOutWire pos ⟨q.1 - 1, by have hq : q.1 < 1 + W_tag := q.2; omega⟩
  | .mZeroOff pos => fun q =>
      if hq0 : q.1 = 0 then actWire pos
      else offOutWire pos ⟨q.1 - 1, by have hq : q.1 < 1 + B_pos := q.2; omega⟩
  | .mZeroRem pos => fun q =>
      if hq0 : q.1 = 0 then actWire pos
      else Sum.inl (.vRem pos ⟨q.1 - 1, by have hq : q.1 < 1 + B_pos := q.2; omega⟩)
  | .mRemAdd pos => fun q =>
      if h1 : q.1 < B_pos then Sum.inl (.vRemDec pos ⟨q.1, h1⟩)
      else if h2 : q.1 < 2 * B_pos then
        if q.1 = B_pos then actWire pos else Sum.inl .vFalse
      else Sum.inl (.vRem pos ⟨q.1 - 2 * B_pos, by have hq : q.1 < 3 * B_pos := q.2; omega⟩)
  | .mOffAdd pos => fun q =>
      if h1 : q.1 < B_pos then offOutWire pos ⟨q.1, h1⟩
      else if h2 : q.1 < 2 * B_pos then
        if q.1 = B_pos then Sum.inl (.vCont pos) else Sum.inl .vFalse
      else Sum.inl (.vOffInc pos ⟨q.1 - 2 * B_pos, by have hq : q.1 < 3 * B_pos := q.2; omega⟩)
  | .mOffZero pos => fun q =>
      if h1 : q.1 < B_pos then offOutWire pos ⟨q.1, h1⟩ else Sum.inl (.vOffZero pos)
  | .mRemGt1 pos => fun q =>
      if h1 : q.1 < B_pos then constBit 1 ⟨q.1, h1⟩
      else if h2 : q.1 < 2 * B_pos then Sum.inl (.vRemDec pos ⟨q.1 - B_pos, by omega⟩)
      else Sum.inl (.vRemGt1 pos)
  | .mCont pos => fun q =>
      if q.1 = 0 then actWire pos
      else if q.1 = 1 then Sum.inl (.vRemGt1 pos)
      else Sum.inl (.vCont pos)
  | .mIsStart pos => fun q =>
      if q.1 = 0 then actWire pos
      else if q.1 = 1 then Sum.inl (.vOffZero pos)
      else Sum.inl (.vIsStart pos)
  | .mFirstStart => fun q =>
      let p0 : Fin T_buf := ⟨0, hTpos⟩
      if q.1 = 0 then actWire p0 else Sum.inl (.vIsStart p0)
  | .mStepTag pos => fun q =>
      if hp : pos.1 + 1 < T_buf then
        let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
        if hq0 : q.1 = 0 then Sum.inl (.vCont pos)
        else if hq : q.1 < 1 + W_tag then tagOutWire pos ⟨q.1 - 1, by omega⟩
        else tagOutWire pos' ⟨q.1 - 1 - W_tag, by have hqt : q.1 < 1 + 2 * W_tag := q.2; omega⟩
      else Sum.inl .vFalse
  | .mStepOff pos => fun q =>
      if hp : pos.1 + 1 < T_buf then
        let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
        if hq0 : q.1 = 0 then Sum.inl (.vCont pos)
        else if hq : q.1 < 1 + B_pos then Sum.inl (.vOffInc pos ⟨q.1 - 1, by omega⟩)
        else offOutWire pos' ⟨q.1 - 1 - B_pos, by have hqt : q.1 < 1 + 2 * B_pos := q.2; omega⟩
      else Sum.inl .vFalse
  | .mStepRem pos => fun q =>
      if hp : pos.1 + 1 < T_buf then
        let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
        if hq0 : q.1 = 0 then Sum.inl (.vCont pos)
        else if hq : q.1 < 1 + B_pos then Sum.inl (.vRemDec pos ⟨q.1 - 1, by omega⟩)
        else Sum.inl (.vRem pos' ⟨q.1 - 1 - B_pos, by have hqt : q.1 < 1 + 2 * B_pos := q.2; omega⟩)
      else Sum.inl .vFalse
  | .mStepNew pos => fun q =>
      if hp : pos.1 + 1 < T_buf then
        let pos' : Fin T_buf := ⟨pos.1 + 1, hp⟩
        if q.1 = 0 then actWire pos'
        else if q.1 = 1 then Sum.inl (.vCont pos)
        else Sum.inl (.vIsStart pos')
      else Sum.inl .vFalse
  | .mLastEnd => fun q =>
      let pL : Fin T_buf := ⟨T_buf - 1, by omega⟩
      if q.1 = 0 then actWire pL else Sum.inl (.vCont pL)
  | .mMatch => fun p =>
      let recWM := 1 + B_pos + (B_pos + W_tag)
      let slot := p.1 / recWM
      let off := p.1 % recWM
      if hA : slot < R then
        let x : Fin R := ⟨slot, hA⟩
        if hoff0 : off = 0 then Sum.inl (.vLenPos x)
        else if h1 : off < 1 + B_pos then Sum.inl (.vPref ⟨x.1, by omega⟩ ⟨off - 1, by omega⟩)
        else if h2 : off < 1 + 2 * B_pos then lenWire x ⟨off - 1 - B_pos, by omega⟩
        else tagWire x ⟨off - 1 - 2 * B_pos, by
          have hoff : off < recWM := Nat.mod_lt _ (by dsimp only [recWM]; omega)
          dsimp only [recWM] at hoff; omega⟩
      else if hB : slot < R + T_buf then
        let pos : Fin T_buf := ⟨slot - R, by omega⟩
        if hoff0 : off = 0 then Sum.inl (.vIsStart pos)
        else if h1 : off < 1 + B_pos then constBit pos.1 ⟨off - 1, by omega⟩
        else if h2 : off < 1 + 2 * B_pos then Sum.inl (.vRem pos ⟨off - 1 - B_pos, by omega⟩)
        else tagOutWire pos ⟨off - 1 - 2 * B_pos, by
          have hoff : off < recWM := Nat.mod_lt _ (by dsimp only [recWM]; omega)
          dsimp only [recWM] at hoff; omega⟩
      else Sum.inl .vFalse

private def runModNet {K : Type} [Field K] {R T_buf B_pos W_tag : ℕ}
    (N_add : TensorNet K (3 * B_pos))
    (N_le : TensorNet K (2 * B_pos + 1))
    (N_match : TensorNet K ((R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))))
    (N_eqZ : TensorNet K (B_pos + 1))
    (N_zpT : TensorNet K (1 + W_tag))
    (N_zpB : TensorNet K (1 + B_pos))
    (N_eqT : TensorNet K (1 + 2 * W_tag))
    (N_eqB : TensorNet K (1 + 2 * B_pos)) :
    ∀ m : RunMod R T_buf B_pos, TensorNet K (runArity R T_buf B_pos W_tag m)
  | .mFalse => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
  | .mTrue => singleVertNet 1 (fun a => if a 0 = true then 1 else 0)
  | .mPrefZero _ => singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
  | .mPrefAdd _ => N_add
  | .mTotLe => N_le
  | .mLenZero _ => N_eqZ
  | .mLenPos _ => singleVertNet 2 (fun a => if a 1 = !a 0 then 1 else 0)
  | .mPosLt _ => N_le
  | .mActEq _ => singleVertNet 2 (fun a => if a 0 = a 1 then 1 else 0)
  | .mZeroTag _ => N_zpT
  | .mZeroOff _ => N_zpB
  | .mZeroRem _ => N_zpB
  | .mRemAdd _ => N_add
  | .mOffAdd _ => N_add
  | .mOffZero _ => N_eqZ
  | .mRemGt1 _ => N_le
  | .mCont _ => singleVertNet 3 (fun a => if a 2 = (a 0 && a 1) then 1 else 0)
  | .mIsStart _ => singleVertNet 3 (fun a => if a 2 = (a 0 && a 1) then 1 else 0)
  | .mFirstStart => singleVertNet 2 (fun a => if a 0 = true → a 1 = true then 1 else 0)
  | .mStepTag _ => N_eqT
  | .mStepOff _ => N_eqB
  | .mStepRem _ => N_eqB
  | .mStepNew _ => singleVertNet 3 (fun a => if a 0 = true ∧ a 1 = false → a 2 = true then 1 else 0)
  | .mLastEnd => singleVertNet 2 (fun a => if a 0 = true → a 1 = false then 1 else 0)
  | .mMatch => N_match

/-- Helper for the `mMatch` module inside `runExpand_net_eval_iff`. -/
private lemma runExpand_net_eval_mMatch {K : Type} [Field K] {R T_buf B_pos W_tag : ℕ}
    (hTpos : 1 ≤ T_buf) (hTB : T_buf < 2 ^ B_pos)
    (N_match : TensorNet K ((R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))))
    (hMatchE : ∀ x : Fin ((R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))) → Bool,
      let recWM := 1 + B_pos + (B_pos + W_tag)
      let actA (i : Fin R) : Bool := x ⟨i.1 * recWM, by
        have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let keyA (i : Fin R) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨i.1 * recWM + 1 + b.1, by
        have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let valA (i : Fin R) (b : Fin (B_pos + W_tag)) : Bool := x ⟨i.1 * recWM + 1 + B_pos + b.1, by
        have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let actB (j : Fin (T_buf + 1)) : Bool := x ⟨(R + j.1) * recWM, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let keyB (j : Fin (T_buf + 1)) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨(R + j.1) * recWM + 1 + b.1, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let valB (j : Fin (T_buf + 1)) (b : Fin (B_pos + W_tag)) : Bool := x ⟨(R + j.1) * recWM + 1 + B_pos + b.1, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      N_match.eval x =
        if (∀ i₁ i₂ : Fin R, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin (T_buf + 1), actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin R, actA i = true → ∃ j : Fin (T_buf + 1), actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin (T_buf + 1), actB j = true → ∃ i : Fin R, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0)
    (assign : RunVar R T_buf B_pos → Bool)
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool)
    (hF : assign .vFalse = false) (hT : assign .vTrue = true) :
    N_match.eval (fun p => Sum.elim assign input (runWire R T_buf B_pos W_tag hTpos .mMatch p)) = 1 ↔
      runModSat hTpos assign input .mMatch := by
  let recWM : ℕ := 1 + B_pos + (B_pos + W_tag)
  have hrecW_pos : 0 < recWM := by dsimp only [recWM]; omega
  let f : Fin ((R + (T_buf + 1)) * recWM) → Bool :=
    fun p => Sum.elim assign input (runWire R T_buf B_pos W_tag hTpos .mMatch p)
  have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
    by_cases hP : P <;> simp [hP]
  have hConst : ∀ n (hn : n < 2 ^ B_pos),
      bitsToNat (fun b : Fin B_pos =>
        Sum.elim assign input (if Nat.testBit n b.1 then Sum.inl .vTrue else Sum.inl .vFalse)) = n := by
    intro n hn
    have hfun : (fun b : Fin B_pos =>
          Sum.elim assign input (if Nat.testBit n b.1 then Sum.inl .vTrue else Sum.inl .vFalse)) =
        (fun b : Fin B_pos => Nat.testBit n b.1) := by
      funext b; split_ifs with ht <;> simp [hT, hF, ht]
    rw [hfun, bitsToNat_natToBits hn]
  change N_match.eval f = 1 ↔ _
  rw [hMatchE f]; dsimp only; rw [hite1]; dsimp only [runModSat]
  have hdivA : ∀ (i : Fin R) (off : ℕ), off < recWM →
      (i.1 * (1 + B_pos + (B_pos + W_tag)) + off) / (1 + B_pos + (B_pos + W_tag)) = i.1 ∧
      (i.1 * (1 + B_pos + (B_pos + W_tag)) + off) % (1 + B_pos + (B_pos + W_tag)) = off := fun i off hoff => by
    dsimp only [recWM] at hoff hrecW_pos
    exact ⟨by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hrecW_pos, Nat.div_eq_of_lt hoff, zero_add],
           by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]⟩
  have hdivB : ∀ (j : Fin (T_buf + 1)) (off : ℕ), off < recWM →
      ((R + j.1) * (1 + B_pos + (B_pos + W_tag)) + off) / (1 + B_pos + (B_pos + W_tag)) = R + j.1 ∧
      ((R + j.1) * (1 + B_pos + (B_pos + W_tag)) + off) % (1 + B_pos + (B_pos + W_tag)) = off := fun j off hoff => by
    dsimp only [recWM] at hoff hrecW_pos
    exact ⟨by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hrecW_pos, Nat.div_eq_of_lt hoff, zero_add],
           by rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff]⟩
  have hActA : ∀ i : Fin R, f ⟨i.1 * recWM, by
      have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩ = assign (.vLenPos i) := by
    intro i; have hd := hdivA i 0 hrecW_pos; simp only [add_zero] at hd
    dsimp only [f, runWire, recWM]; simp [hd.1, hd.2, i.2]
  have hKeyA : ∀ i : Fin R, bitsToNat (fun b : Fin B_pos => f ⟨i.1 * recWM + 1 + b.1, by
      have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩) =
      bitsToNat (fun b => assign (.vPref ⟨i.1, by omega⟩ b)) := by
    intro i; congr 1; funext b
    have hd := hdivA i (1 + b.1) (by dsimp only [recWM]; omega)
    have h1 : i.1 * (1 + B_pos + (B_pos + W_tag)) + 1 + b.1 =
        i.1 * (1 + B_pos + (B_pos + W_tag)) + (1 + b.1) := by omega
    have hne0 : 1 + b.1 ≠ 0 := by omega
    have hlt1 : 1 + b.1 < 1 + B_pos := by omega
    dsimp only [f, runWire, recWM]; simp [h1, hd.1, hd.2, i.2, hne0, hlt1]
  have hActB : ∀ j : Fin (T_buf + 1), f ⟨(R + j.1) * recWM, by
      have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩ =
      if hj : j.1 < T_buf then assign (.vIsStart ⟨j.1, hj⟩) else false := by
    intro j; have hd := hdivB j 0 hrecW_pos; simp only [add_zero] at hd
    have hnotA : ¬ (R + j.1 < R) := by omega
    dsimp only [f, runWire, recWM]
    by_cases hj : j.1 < T_buf
    · have hB : R + j.1 < R + T_buf := by omega
      simp [hd.1, hd.2, hnotA, hB, hj]
    · have hnotB : ¬ (R + j.1 < R + T_buf) := by omega
      simp [hd.1, hd.2, hnotA, hnotB, hj, hF]
  have hKeyB : ∀ (j : Fin (T_buf + 1)) (hj : j.1 < T_buf),
      bitsToNat (fun b : Fin B_pos => f ⟨(R + j.1) * recWM + 1 + b.1, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩) = j.1 := by
    intro j hj
    trans (bitsToNat fun b : Fin B_pos =>
        Sum.elim assign input (if Nat.testBit j.1 b.1 then Sum.inl .vTrue else Sum.inl .vFalse))
    · congr 1; funext b
      have hd := hdivB j (1 + b.1) (by dsimp only [recWM]; omega)
      have h1 : (R + j.1) * (1 + B_pos + (B_pos + W_tag)) + 1 + b.1 =
          (R + j.1) * (1 + B_pos + (B_pos + W_tag)) + (1 + b.1) := by omega
      have hnotA : ¬ (R + j.1 < R) := by omega
      have hB : R + j.1 < R + T_buf := by omega
      have hne0 : 1 + b.1 ≠ 0 := by omega
      have hlt1 : 1 + b.1 < 1 + B_pos := by omega
      dsimp only [f, runWire, recWM]; simp [h1, hd.1, hd.2, hnotA, hB, hne0, hlt1]
    · exact hConst j.1 (lt_trans hj hTB)
  have hValIff : ∀ (i : Fin R) (j : Fin (T_buf + 1)) (hj : j.1 < T_buf),
      ((fun b : Fin (B_pos + W_tag) => f ⟨(R + j.1) * recWM + 1 + B_pos + b.1, by
          have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩) =
       (fun b : Fin (B_pos + W_tag) => f ⟨i.1 * recWM + 1 + B_pos + b.1, by
          have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩)) ↔
      (bitsToNat (fun b => assign (.vRem ⟨j.1, hj⟩ b)) = runLen input i ∧
       runTagOut input ⟨j.1, hj⟩ = runTag input i) := by
    intro i j hj
    have hEvalA : ∀ b : Fin (B_pos + W_tag),
        f ⟨i.1 * recWM + 1 + B_pos + b.1, by
          have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩ =
        if hb : b.1 < B_pos then
          input ⟨i.1 * (B_pos + W_tag) + b.1, by
            have h1 : (i.1 + 1) * (B_pos + W_tag) ≤ R * (B_pos + W_tag) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; unfold runTotW; omega⟩
        else runTag input i ⟨b.1 - B_pos, by omega⟩ := by
      intro b
      have hdA := hdivA i (1 + B_pos + b.1) (by dsimp only [recWM]; omega)
      have h1A : i.1 * (1 + B_pos + (B_pos + W_tag)) + 1 + B_pos + b.1 =
          i.1 * (1 + B_pos + (B_pos + W_tag)) + (1 + B_pos + b.1) := by omega
      have hne0 : 1 + B_pos + b.1 ≠ 0 := by omega
      have hn1 : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
      dsimp only [f, runWire, runTag, recWM]
      simp only [h1A, hdA.1, hdA.2, i.2, hne0, hn1, ↓reduceDIte, ↓reduceIte]
      by_cases hb : b.1 < B_pos
      · have hlt2 : 1 + B_pos + b.1 < 1 + 2 * B_pos := by omega
        have hs : 1 + B_pos + b.1 - 1 - B_pos = b.1 := by omega
        simp [hb, hlt2, hs]
      · have hn2 : ¬ (1 + B_pos + b.1 < 1 + 2 * B_pos) := by omega
        have hs : 1 + B_pos + b.1 - 1 - 2 * B_pos = b.1 - B_pos := by omega
        simp [hb, hn2, hs]
    have hEvalB : ∀ b : Fin (B_pos + W_tag),
        f ⟨(R + j.1) * recWM + 1 + B_pos + b.1, by
          have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩ =
        if hb : b.1 < B_pos then assign (.vRem ⟨j.1, hj⟩ ⟨b.1, hb⟩)
        else runTagOut input ⟨j.1, hj⟩ ⟨b.1 - B_pos, by omega⟩ := by
      intro b
      have hdB := hdivB j (1 + B_pos + b.1) (by dsimp only [recWM]; omega)
      have h1B : (R + j.1) * (1 + B_pos + (B_pos + W_tag)) + 1 + B_pos + b.1 =
          (R + j.1) * (1 + B_pos + (B_pos + W_tag)) + (1 + B_pos + b.1) := by omega
      have hnotA : ¬ (R + j.1 < R) := by omega
      have hB : R + j.1 < R + T_buf := by omega
      have hne0 : 1 + B_pos + b.1 ≠ 0 := by omega
      have hn1 : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
      dsimp only [f, runWire, runTagOut, recWM]
      simp only [h1B, hdB.1, hdB.2, hnotA, hB, hne0, hn1, ↓reduceDIte, ↓reduceIte,
        Nat.add_sub_cancel_left]
      by_cases hb : b.1 < B_pos
      · have hlt2 : 1 + B_pos + b.1 < 1 + 2 * B_pos := by omega
        have hs : 1 + B_pos + b.1 - 1 - B_pos = b.1 := by omega
        simp [hb, hlt2, hs]
      · have hn2 : ¬ (1 + B_pos + b.1 < 1 + 2 * B_pos) := by omega
        have hs : 1 + B_pos + b.1 - 1 - 2 * B_pos = b.1 - B_pos := by omega
        simp [hb, hn2, hs]
    constructor
    · intro heq
      refine ⟨?_, ?_⟩
      · unfold runLen; congr 1; funext b
        have hb := congrFun heq ⟨b.1, by omega⟩
        rw [hEvalB, hEvalA] at hb; simpa [b.2] using hb
      · funext b
        have hb := congrFun heq ⟨B_pos + b.1, by omega⟩
        rw [hEvalB, hEvalA] at hb
        have hn : ¬ (B_pos + b.1 < B_pos) := by omega
        have hs : B_pos + b.1 - B_pos = b.1 := by omega
        simpa [hn, hs] using hb
    · rintro ⟨hlen, htag⟩; funext b; rw [hEvalB, hEvalA]
      by_cases hb : b.1 < B_pos
      · simp only [hb, ↓reduceDIte]
        exact congrFun (bitsToNat_injective hlen) ⟨b.1, hb⟩
      · simp only [hb, ↓reduceDIte]; exact congrFun htag ⟨b.1 - B_pos, by omega⟩
  constructor
  · rintro ⟨hI1, hI2, hAB, hBA⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ h1 h2 hk
      exact hI1 i₁ i₂ (by rw [hActA]; exact h1) (by rw [hActA]; exact h2) (by rw [hKeyA, hKeyA]; exact hk)
    · intro p₁ p₂ _ _ hp; exact Fin.ext hp
    · intro i hi
      obtain ⟨j, hjAct, hjKey, hjVal⟩ := hAB i (by rw [hActA]; exact hi)
      rw [hActB] at hjAct
      have hjT : j.1 < T_buf := by by_contra h; rw [dif_neg h] at hjAct; exact Bool.false_ne_true hjAct
      rw [dif_pos hjT] at hjAct
      rw [hKeyB j hjT, hKeyA i] at hjKey
      obtain ⟨hlen, htag⟩ := (hValIff i j hjT).mp hjVal
      exact ⟨⟨j.1, hjT⟩, hjAct, hjKey, hlen, htag⟩
    · intro pos hst
      let j : Fin (T_buf + 1) := ⟨pos.1, by omega⟩
      have hjAct : f ⟨(R + j.1) * recWM, by
          have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩ = true := by
        rw [hActB j, dif_pos pos.2]; exact hst
      obtain ⟨i, hiAct, hiKey, hiVal⟩ := hBA j hjAct
      rw [hActA] at hiAct; rw [hKeyA i, hKeyB j pos.2] at hiKey
      obtain ⟨hlen, htag⟩ := (hValIff i j pos.2).mp hiVal.symm
      exact ⟨i, hiAct, hiKey, hlen.symm, htag.symm⟩
  · rintro ⟨hI1, hI2, hAB, hBA⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i₁ i₂ h1 h2 hk
      rw [hActA] at h1 h2; rw [hKeyA, hKeyA] at hk; exact hI1 i₁ i₂ h1 h2 hk
    · intro j₁ j₂ h1 h2 hk
      rw [hActB] at h1 h2
      have hj1 : j₁.1 < T_buf := by by_contra h; rw [dif_neg h] at h1; exact Bool.false_ne_true h1
      have hj2 : j₂.1 < T_buf := by by_contra h; rw [dif_neg h] at h2; exact Bool.false_ne_true h2
      rw [hKeyB j₁ hj1, hKeyB j₂ hj2] at hk; exact Fin.ext hk
    · intro i hi
      rw [hActA] at hi
      obtain ⟨pos, hst, hkey, hlen, htag⟩ := hAB i hi
      let j : Fin (T_buf + 1) := ⟨pos.1, by omega⟩
      refine ⟨j, ?_, ?_, ?_⟩
      · rw [hActB j, dif_pos pos.2]; exact hst
      · rw [hKeyB j pos.2, hKeyA i]; exact hkey
      · exact (hValIff i j pos.2).mpr ⟨hlen, htag⟩
    · intro j hj
      rw [hActB] at hj
      have hjT : j.1 < T_buf := by by_contra h; rw [dif_neg h] at hj; exact Bool.false_ne_true hj
      rw [dif_pos hjT] at hj
      obtain ⟨i, hi, hkey, hlen, htag⟩ := hBA ⟨j.1, hjT⟩ hj
      refine ⟨i, ?_, ?_, ?_⟩
      · rw [hActA]; exact hi
      · rw [hKeyA i, hKeyB j hjT]; exact hkey
      · exact ((hValIff i j hjT).mpr ⟨hlen.symm, htag.symm⟩).symm

/-- Bridge: `(runModNet ... m).eval = if runModSat ... m then 1 else 0` whenever `vFalse = false` and `vTrue = true`. -/
private lemma runExpand_net_eval_iff {K : Type} [Field K] {R T_buf B_pos W_tag : ℕ}
    (hTpos : 1 ≤ T_buf) (hTB : T_buf < 2 ^ B_pos) (hBpos : 1 ≤ B_pos)
    (N_add : TensorNet K (3 * B_pos))
    (hAddE : ∀ x : Fin (3 * B_pos) → Bool, N_add.eval x =
      if bitsToNat (fun i : Fin B_pos => x ⟨i.1, by omega⟩) +
         bitsToNat (fun i : Fin B_pos => x ⟨B_pos + i.1, by omega⟩) =
         bitsToNat (fun i : Fin B_pos => x ⟨2 * B_pos + i.1, by omega⟩) then 1 else 0)
    (N_le : TensorNet K (2 * B_pos + 1))
    (hLeE : ∀ x : Fin (2 * B_pos + 1) → Bool, N_le.eval x =
      if x ⟨2 * B_pos, by omega⟩ =
          decide (bitsToNat (fun i : Fin B_pos => x ⟨i.1, by omega⟩) ≤
                  bitsToNat (fun i : Fin B_pos => x ⟨B_pos + i.1, by omega⟩)) then 1 else 0)
    (N_match : TensorNet K ((R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))))
    (hMatchE : ∀ x : Fin ((R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))) → Bool,
      let recWM := 1 + B_pos + (B_pos + W_tag)
      let actA (i : Fin R) : Bool := x ⟨i.1 * recWM, by
        have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let keyA (i : Fin R) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨i.1 * recWM + 1 + b.1, by
        have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let valA (i : Fin R) (b : Fin (B_pos + W_tag)) : Bool := x ⟨i.1 * recWM + 1 + B_pos + b.1, by
        have h1 : (i.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let actB (j : Fin (T_buf + 1)) : Bool := x ⟨(R + j.1) * recWM, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let keyB (j : Fin (T_buf + 1)) : ℕ := bitsToNat fun b : Fin B_pos => x ⟨(R + j.1) * recWM + 1 + b.1, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      let valB (j : Fin (T_buf + 1)) (b : Fin (B_pos + W_tag)) : Bool := x ⟨(R + j.1) * recWM + 1 + B_pos + b.1, by
        have h1 : (R + j.1 + 1) * recWM ≤ (R + (T_buf + 1)) * recWM := Nat.mul_le_mul_right recWM (by omega)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
      N_match.eval x =
        if (∀ i₁ i₂ : Fin R, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin (T_buf + 1), actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin R, actA i = true → ∃ j : Fin (T_buf + 1), actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin (T_buf + 1), actB j = true → ∃ i : Fin R, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0)
    (N_eqZ : TensorNet K (B_pos + 1))
    (hEqZE : ∀ x : Fin (B_pos + 1) → Bool, N_eqZ.eval x =
      if x ⟨B_pos, by omega⟩ = decide (∀ i : Fin B_pos, x ⟨i.1, by omega⟩ = false) then 1 else 0)
    (N_zpT : TensorNet K (1 + W_tag))
    (hZpTE : ∀ x : Fin (1 + W_tag) → Bool, N_zpT.eval x =
      if x ⟨0, by omega⟩ = false → ∀ i : Fin W_tag, x ⟨1 + i.1, by omega⟩ = false then 1 else 0)
    (N_zpB : TensorNet K (1 + B_pos))
    (hZpBE : ∀ x : Fin (1 + B_pos) → Bool, N_zpB.eval x =
      if x ⟨0, by omega⟩ = false → ∀ i : Fin B_pos, x ⟨1 + i.1, by omega⟩ = false then 1 else 0)
    (N_eqT : TensorNet K (1 + 2 * W_tag))
    (hEqTE : ∀ x : Fin (1 + 2 * W_tag) → Bool, N_eqT.eval x =
      if x ⟨0, by omega⟩ = true → ∀ i : Fin W_tag, x ⟨1 + i.1, by omega⟩ = x ⟨1 + W_tag + i.1, by omega⟩ then 1 else 0)
    (N_eqB : TensorNet K (1 + 2 * B_pos))
    (hEqBE : ∀ x : Fin (1 + 2 * B_pos) → Bool, N_eqB.eval x =
      if x ⟨0, by omega⟩ = true → ∀ i : Fin B_pos, x ⟨1 + i.1, by omega⟩ = x ⟨1 + B_pos + i.1, by omega⟩ then 1 else 0)
    (assign : RunVar R T_buf B_pos → Bool)
    (input : Fin (runTotW R T_buf B_pos W_tag) → Bool) :
    (∀ m : RunMod R T_buf B_pos,
      (runModNet N_add N_le N_match N_eqZ N_zpT N_zpB N_eqT N_eqB m).eval
        (fun p => Sum.elim assign input (runWire R T_buf B_pos W_tag hTpos m p)) = 0 ∨
      (runModNet N_add N_le N_match N_eqZ N_zpT N_zpB N_eqT N_eqB m).eval
        (fun p => Sum.elim assign input (runWire R T_buf B_pos W_tag hTpos m p)) = 1) ∧
    ((∀ m : RunMod R T_buf B_pos,
      (runModNet N_add N_le N_match N_eqZ N_zpT N_zpB N_eqT N_eqB m).eval
        (fun p => Sum.elim assign input (runWire R T_buf B_pos W_tag hTpos m p)) = 1) ↔
      (∀ m : RunMod R T_buf B_pos, runModSat hTpos assign input m)) := by
  let net := runModNet (R := R) (T_buf := T_buf) (B_pos := B_pos) (W_tag := W_tag)
    N_add N_le N_match N_eqZ N_zpT N_zpB N_eqT N_eqB
  let wire := runWire R T_buf B_pos W_tag hTpos
  have hite1 : ∀ (P : Prop) [Decidable P], ((if P then (1 : K) else 0) = 1) ↔ P := fun P _ => by
    by_cases hP : P
    · simp [hP]
    · simp [hP]
  have h01 : ∀ m : RunMod R T_buf B_pos,
      (net m).eval (fun p => Sum.elim assign input (wire m p)) = 0 ∨
      (net m).eval (fun p => Sum.elim assign input (wire m p)) = 1 := fun m => by
    cases m with
    | mFalse => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mTrue => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mPrefZero _ => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mPrefAdd x =>
      let f : Fin (3 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mPrefAdd x) p)
      change N_add.eval f = 0 ∨ N_add.eval f = 1; rw [hAddE f]; split_ifs <;> simp
    | mTotLe =>
      let f : Fin (2 * B_pos + 1) → Bool := fun p => Sum.elim assign input (wire .mTotLe p)
      change N_le.eval f = 0 ∨ N_le.eval f = 1; rw [hLeE f]; split_ifs <;> simp
    | mLenZero x =>
      let f : Fin (B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mLenZero x) p)
      change N_eqZ.eval f = 0 ∨ N_eqZ.eval f = 1; rw [hEqZE f]; split_ifs <;> simp
    | mLenPos _ => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mPosLt pos =>
      let f : Fin (2 * B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mPosLt pos) p)
      change N_le.eval f = 0 ∨ N_le.eval f = 1; rw [hLeE f]; split_ifs <;> simp
    | mActEq _ => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mZeroTag pos =>
      let f : Fin (1 + W_tag) → Bool := fun p => Sum.elim assign input (wire (.mZeroTag pos) p)
      change N_zpT.eval f = 0 ∨ N_zpT.eval f = 1; rw [hZpTE f]; split_ifs <;> simp
    | mZeroOff pos =>
      let f : Fin (1 + B_pos) → Bool := fun p => Sum.elim assign input (wire (.mZeroOff pos) p)
      change N_zpB.eval f = 0 ∨ N_zpB.eval f = 1; rw [hZpBE f]; split_ifs <;> simp
    | mZeroRem pos =>
      let f : Fin (1 + B_pos) → Bool := fun p => Sum.elim assign input (wire (.mZeroRem pos) p)
      change N_zpB.eval f = 0 ∨ N_zpB.eval f = 1; rw [hZpBE f]; split_ifs <;> simp
    | mRemAdd pos =>
      let f : Fin (3 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mRemAdd pos) p)
      change N_add.eval f = 0 ∨ N_add.eval f = 1; rw [hAddE f]; split_ifs <;> simp
    | mOffAdd pos =>
      let f : Fin (3 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mOffAdd pos) p)
      change N_add.eval f = 0 ∨ N_add.eval f = 1; rw [hAddE f]; split_ifs <;> simp
    | mOffZero pos =>
      let f : Fin (B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mOffZero pos) p)
      change N_eqZ.eval f = 0 ∨ N_eqZ.eval f = 1; rw [hEqZE f]; split_ifs <;> simp
    | mRemGt1 pos =>
      let f : Fin (2 * B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mRemGt1 pos) p)
      change N_le.eval f = 0 ∨ N_le.eval f = 1; rw [hLeE f]; split_ifs <;> simp
    | mCont _ => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mIsStart _ => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mFirstStart => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mStepTag pos =>
      let f : Fin (1 + 2 * W_tag) → Bool := fun p => Sum.elim assign input (wire (.mStepTag pos) p)
      change N_eqT.eval f = 0 ∨ N_eqT.eval f = 1; rw [hEqTE f]; split_ifs <;> simp
    | mStepOff pos =>
      let f : Fin (1 + 2 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mStepOff pos) p)
      change N_eqB.eval f = 0 ∨ N_eqB.eval f = 1; rw [hEqBE f]; split_ifs <;> simp
    | mStepRem pos =>
      let f : Fin (1 + 2 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mStepRem pos) p)
      change N_eqB.eval f = 0 ∨ N_eqB.eval f = 1; rw [hEqBE f]; split_ifs <;> simp
    | mStepNew _ => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mLastEnd => dsimp only [net, runModNet, runArity]; rw [singleVertNet_eval]; split_ifs <;> simp
    | mMatch =>
      let f : Fin ((R + (T_buf + 1)) * (1 + B_pos + (B_pos + W_tag))) → Bool :=
        fun p => Sum.elim assign input (wire .mMatch p)
      change N_match.eval f = 0 ∨ N_match.eval f = 1; rw [hMatchE f]; dsimp only; split_ifs <;> simp
  have hF_iff : (net .mFalse).eval (fun p => Sum.elim assign input (wire .mFalse p)) = 1 ↔
      assign .vFalse = false := by
    dsimp only [net, runModNet, wire, runWire, runArity]; rw [singleVertNet_eval, hite1]; rfl
  have hT_iff : (net .mTrue).eval (fun p => Sum.elim assign input (wire .mTrue p)) = 1 ↔
      assign .vTrue = true := by
    dsimp only [net, runModNet, wire, runWire, runArity]; rw [singleVertNet_eval, hite1]; rfl
  have hOne : assign .vFalse = false → assign .vTrue = true → ∀ m : RunMod R T_buf B_pos,
      (net m).eval (fun p => Sum.elim assign input (wire m p)) = 1 ↔
      runModSat hTpos assign input m := by
    intro hF hT m
    have hConst : ∀ n (hn : n < 2 ^ B_pos),
        bitsToNat (fun b : Fin B_pos =>
          Sum.elim assign input (if Nat.testBit n b.1 then Sum.inl .vTrue else Sum.inl .vFalse)) = n := by
      intro n hn
      have hfun : (fun b : Fin B_pos =>
            Sum.elim assign input (if Nat.testBit n b.1 then Sum.inl .vTrue else Sum.inl .vFalse)) =
          (fun b : Fin B_pos => Nat.testBit n b.1) := by
        funext b; split_ifs with ht <;> simp [hT, hF, ht]
      rw [hfun, bitsToNat_natToBits hn]
    cases m with
    | mFalse => exact hF_iff
    | mTrue => exact hT_iff
    | mPrefZero b =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runArity]; rw [singleVertNet_eval, hite1]; rfl
    | mPrefAdd x =>
      let f : Fin (3 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mPrefAdd x) p)
      change N_add.eval f = 1 ↔ _; rw [hAddE f, hite1]; dsimp only [runModSat]
      have ha : (fun b : Fin B_pos => f ⟨b.1, by omega⟩) = fun b => assign (.vPref ⟨x.1, by omega⟩ b) := by
        funext b; dsimp only [f, wire, runWire]; simp [b.2]
      have hb : bitsToNat (fun b : Fin B_pos => f ⟨B_pos + b.1, by omega⟩) = runLen input x := by
        unfold runLen; congr 1; funext b; dsimp only [f, wire, runWire]
        have h1 : ¬ (B_pos + b.1 < B_pos) := by omega
        have h2 : B_pos + b.1 < 2 * B_pos := by omega
        simp [h1, h2]
      have hc : (fun b : Fin B_pos => f ⟨2 * B_pos + b.1, by omega⟩) = fun b => assign (.vPref ⟨x.1 + 1, by omega⟩ b) := by
        funext b; dsimp only [f, wire, runWire]
        have h1 : ¬ (2 * B_pos + b.1 < B_pos) := by omega
        have h2 : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
        have hsub : 2 * B_pos + b.1 - 2 * B_pos = b.1 := by omega
        simp [h1, h2, hsub]
      rw [ha, hb, hc]
    | mTotLe =>
      let f : Fin (2 * B_pos + 1) → Bool := fun p => Sum.elim assign input (wire .mTotLe p)
      change N_le.eval f = 1 ↔ _; rw [hLeE f, hite1]; dsimp only [runModSat]
      have ha : (fun b : Fin B_pos => f ⟨b.1, by omega⟩) = fun b => assign (.vPref ⟨R, by omega⟩ b) := by
        funext b; dsimp only [f, wire, runWire]; simp [b.2]
      have hb : bitsToNat (fun b : Fin B_pos => f ⟨B_pos + b.1, by omega⟩) = T_buf := by
        trans (bitsToNat fun b : Fin B_pos =>
          Sum.elim assign input (if Nat.testBit T_buf b.1 then Sum.inl .vTrue else Sum.inl .vFalse))
        · congr 1; funext b; dsimp only [f, wire, runWire]
          have h1 : ¬ (B_pos + b.1 < B_pos) := by omega
          have h2 : B_pos + b.1 < 2 * B_pos := by omega
          simp [h1, h2]
        · exact hConst T_buf hTB
      have hc : f ⟨2 * B_pos, by omega⟩ = true := by
        dsimp only [f, wire, runWire]
        have h1 : ¬ (2 * B_pos < B_pos) := by omega
        have h2 : ¬ (2 * B_pos < 2 * B_pos) := by omega
        simp [h1, h2, hT]
      rw [ha, hb, hc, eq_comm, decide_eq_true_eq]
    | mLenZero x =>
      let f : Fin (B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mLenZero x) p)
      change N_eqZ.eval f = 1 ↔ _; rw [hEqZE f, hite1]; dsimp only [runModSat]
      have h0 : f ⟨B_pos, by omega⟩ = assign (.vLenZero x) := by dsimp only [f, wire, runWire]; simp
      have hiff : (∀ i : Fin B_pos, f ⟨i.1, by omega⟩ = false) ↔ runLen input x = 0 := by
        unfold runLen; rw [bitsToNat_eq_zero_iff]
        refine forall_congr' fun b => ?_; dsimp only [f, wire, runWire]; simp [b.2]
      have hdec : decide (∀ i : Fin B_pos, f ⟨i.1, by omega⟩ = false) = decide (runLen input x = 0) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hiff
      rw [h0, hdec]
    | mLenPos x =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runArity]; rw [singleVertNet_eval, hite1]; simp
    | mPosLt pos =>
      let f : Fin (2 * B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mPosLt pos) p)
      change N_le.eval f = 1 ↔ _; rw [hLeE f, hite1]; dsimp only [runModSat]
      have ha : bitsToNat (fun b : Fin B_pos => f ⟨b.1, by omega⟩) = pos.1 + 1 := by
        trans (bitsToNat fun b : Fin B_pos =>
          Sum.elim assign input (if Nat.testBit (pos.1 + 1) b.1 then Sum.inl .vTrue else Sum.inl .vFalse))
        · congr 1; funext b; dsimp only [f, wire, runWire]; simp [b.2]
        · exact hConst (pos.1 + 1) (by have := pos.2; omega)
      have hb : (fun b : Fin B_pos => f ⟨B_pos + b.1, by omega⟩) = fun b => assign (.vPref ⟨R, by omega⟩ b) := by
        funext b; dsimp only [f, wire, runWire]
        have h1 : ¬ (B_pos + b.1 < B_pos) := by omega
        have h2 : B_pos + b.1 < 2 * B_pos := by omega
        simp [h1, h2]
      have hc : f ⟨2 * B_pos, by omega⟩ = assign (.vPosLt pos) := by
        dsimp only [f, wire, runWire]
        have h1 : ¬ (2 * B_pos < B_pos) := by omega
        have h2 : ¬ (2 * B_pos < 2 * B_pos) := by omega
        simp [h1, h2]
      rw [ha, hb, hc]
    | mActEq pos =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runAct, runArity]; rw [singleVertNet_eval, hite1]; simp
    | mZeroTag pos =>
      let f : Fin (1 + W_tag) → Bool := fun p => Sum.elim assign input (wire (.mZeroTag pos) p)
      change N_zpT.eval f = 1 ↔ _; rw [hZpTE f, hite1]; dsimp only [runModSat]
      have h0 : f ⟨0, by omega⟩ = runAct input pos := by dsimp only [f, wire, runWire, runAct]; simp
      have hb : ∀ b : Fin W_tag, f ⟨1 + b.1, by omega⟩ = runTagOut input pos b := fun b => by
        dsimp only [f, wire, runWire, runTagOut]
        have hne : 1 + b.1 ≠ 0 := by omega
        simp [hne]
      simp only [h0, hb]
    | mZeroOff pos =>
      let f : Fin (1 + B_pos) → Bool := fun p => Sum.elim assign input (wire (.mZeroOff pos) p)
      change N_zpB.eval f = 1 ↔ _; rw [hZpBE f, hite1]; dsimp only [runModSat]
      have h0 : f ⟨0, by omega⟩ = runAct input pos := by dsimp only [f, wire, runWire, runAct]; simp
      have hiff : (∀ b : Fin B_pos, f ⟨1 + b.1, by omega⟩ = false) ↔ runOffOut input pos = 0 := by
        unfold runOffOut; rw [bitsToNat_eq_zero_iff]
        refine forall_congr' fun b => ?_; dsimp only [f, wire, runWire]
        have hne : 1 + b.1 ≠ 0 := by omega
        simp [hne]
      rw [h0, hiff]
    | mZeroRem pos =>
      let f : Fin (1 + B_pos) → Bool := fun p => Sum.elim assign input (wire (.mZeroRem pos) p)
      change N_zpB.eval f = 1 ↔ _; rw [hZpBE f, hite1]; dsimp only [runModSat]
      have h0 : f ⟨0, by omega⟩ = runAct input pos := by dsimp only [f, wire, runWire, runAct]; simp
      have hiff : (∀ b : Fin B_pos, f ⟨1 + b.1, by omega⟩ = false) ↔
          bitsToNat (fun b => assign (.vRem pos b)) = 0 := by
        rw [bitsToNat_eq_zero_iff]
        refine forall_congr' fun b => ?_; dsimp only [f, wire, runWire]
        have hne : 1 + b.1 ≠ 0 := by omega
        simp [hne]
      rw [h0, hiff]
    | mRemAdd pos =>
      let f : Fin (3 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mRemAdd pos) p)
      change N_add.eval f = 1 ↔ _; rw [hAddE f, hite1]; dsimp only [runModSat]
      have ha : (fun b : Fin B_pos => f ⟨b.1, by omega⟩) = fun b => assign (.vRemDec pos b) := by
        funext b; dsimp only [f, wire, runWire]; simp [b.2]
      have hb : bitsToNat (fun b : Fin B_pos => f ⟨B_pos + b.1, by omega⟩) =
          if runAct input pos then 1 else 0 := by
        rw [← bitsToNat_single_bit0 hBpos (runAct input pos)]; congr 1; funext b
        dsimp only [f, wire, runWire, runAct]
        have h1 : ¬ (B_pos + b.1 < B_pos) := by omega
        have h2 : B_pos + b.1 < 2 * B_pos := by omega
        by_cases hb0 : b.1 = 0
        · have hlt2 : B_pos < 2 * B_pos := by omega
          simp [h1, h2, hb0, hlt2]
        · have hne : B_pos + b.1 ≠ B_pos := by omega
          simp [h1, h2, hb0, hne, hF]
      have hc : (fun b : Fin B_pos => f ⟨2 * B_pos + b.1, by omega⟩) = fun b => assign (.vRem pos b) := by
        funext b; dsimp only [f, wire, runWire]
        have h1 : ¬ (2 * B_pos + b.1 < B_pos) := by omega
        have h2 : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
        have hsub : 2 * B_pos + b.1 - 2 * B_pos = b.1 := by omega
        simp [h1, h2, hsub]
      rw [ha, hb, hc]
    | mOffAdd pos =>
      let f : Fin (3 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mOffAdd pos) p)
      change N_add.eval f = 1 ↔ _; rw [hAddE f, hite1]; dsimp only [runModSat]
      have ha : bitsToNat (fun b : Fin B_pos => f ⟨b.1, by omega⟩) = runOffOut input pos := by
        unfold runOffOut; congr 1; funext b; dsimp only [f, wire, runWire]; simp [b.2]
      have hb : bitsToNat (fun b : Fin B_pos => f ⟨B_pos + b.1, by omega⟩) =
          if assign (.vCont pos) then 1 else 0 := by
        rw [← bitsToNat_single_bit0 hBpos (assign (.vCont pos))]; congr 1; funext b
        dsimp only [f, wire, runWire]
        have h1 : ¬ (B_pos + b.1 < B_pos) := by omega
        have h2 : B_pos + b.1 < 2 * B_pos := by omega
        by_cases hb0 : b.1 = 0
        · have hlt2 : B_pos < 2 * B_pos := by omega
          simp [h1, h2, hb0, hlt2]
        · have hne : B_pos + b.1 ≠ B_pos := by omega
          simp [h1, h2, hb0, hne, hF]
      have hc : (fun b : Fin B_pos => f ⟨2 * B_pos + b.1, by omega⟩) = fun b => assign (.vOffInc pos b) := by
        funext b; dsimp only [f, wire, runWire]
        have h1 : ¬ (2 * B_pos + b.1 < B_pos) := by omega
        have h2 : ¬ (2 * B_pos + b.1 < 2 * B_pos) := by omega
        have hsub : 2 * B_pos + b.1 - 2 * B_pos = b.1 := by omega
        simp [h1, h2, hsub]
      rw [ha, hb, hc]
    | mOffZero pos =>
      let f : Fin (B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mOffZero pos) p)
      change N_eqZ.eval f = 1 ↔ _; rw [hEqZE f, hite1]; dsimp only [runModSat]
      have h0 : f ⟨B_pos, by omega⟩ = assign (.vOffZero pos) := by dsimp only [f, wire, runWire]; simp
      have hiff : (∀ i : Fin B_pos, f ⟨i.1, by omega⟩ = false) ↔ runOffOut input pos = 0 := by
        unfold runOffOut; rw [bitsToNat_eq_zero_iff]
        refine forall_congr' fun b => ?_; dsimp only [f, wire, runWire]; simp [b.2]
      have hdec : decide (∀ i : Fin B_pos, f ⟨i.1, by omega⟩ = false) = decide (runOffOut input pos = 0) := by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]; exact hiff
      rw [h0, hdec]
    | mRemGt1 pos =>
      let f : Fin (2 * B_pos + 1) → Bool := fun p => Sum.elim assign input (wire (.mRemGt1 pos) p)
      change N_le.eval f = 1 ↔ _; rw [hLeE f, hite1]; dsimp only [runModSat]
      have ha : bitsToNat (fun b : Fin B_pos => f ⟨b.1, by omega⟩) = 1 := by
        trans (bitsToNat fun b : Fin B_pos =>
          Sum.elim assign input (if Nat.testBit 1 b.1 then Sum.inl .vTrue else Sum.inl .vFalse))
        · congr 1; funext b; dsimp only [f, wire, runWire]; simp [b.2]
        · exact hConst 1 (Nat.one_lt_two_pow (by omega))
      have hb : (fun b : Fin B_pos => f ⟨B_pos + b.1, by omega⟩) = fun b => assign (.vRemDec pos b) := by
        funext b; dsimp only [f, wire, runWire]
        have h1 : ¬ (B_pos + b.1 < B_pos) := by omega
        have h2 : B_pos + b.1 < 2 * B_pos := by omega
        simp [h1, h2]
      have hc : f ⟨2 * B_pos, by omega⟩ = assign (.vRemGt1 pos) := by
        dsimp only [f, wire, runWire]
        have h1 : ¬ (2 * B_pos < B_pos) := by omega
        have h2 : ¬ (2 * B_pos < 2 * B_pos) := by omega
        simp [h1, h2]
      rw [ha, hb, hc]
    | mCont pos =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runAct, runArity]; rw [singleVertNet_eval, hite1]; simp
    | mIsStart pos =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runAct, runArity]; rw [singleVertNet_eval, hite1]; simp
    | mFirstStart =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runAct, runArity]; rw [singleVertNet_eval, hite1]; simp
    | mStepTag pos =>
      let f : Fin (1 + 2 * W_tag) → Bool := fun p => Sum.elim assign input (wire (.mStepTag pos) p)
      change N_eqT.eval f = 1 ↔ _; rw [hEqTE f, hite1]; dsimp only [runModSat]
      by_cases hp : pos.1 + 1 < T_buf
      · have h0 : f ⟨0, by omega⟩ = assign (.vCont pos) := by dsimp only [f, wire, runWire]; simp [hp]
        have h1 : ∀ b : Fin W_tag, f ⟨1 + b.1, by omega⟩ = runTagOut input pos b := fun b => by
          dsimp only [f, wire, runWire, runTagOut]
          have ha : 1 + b.1 ≠ 0 := by omega
          have hb : 1 + b.1 < 1 + W_tag := by omega
          simp [hp, ha, hb]
        have h2 : ∀ b : Fin W_tag, f ⟨1 + W_tag + b.1, by omega⟩ = runTagOut input ⟨pos.1 + 1, hp⟩ b := fun b => by
          dsimp only [f, wire, runWire, runTagOut]
          have ha : 1 + W_tag + b.1 ≠ 0 := by omega
          have hb : ¬ (1 + W_tag + b.1 < 1 + W_tag) := by omega
          have hs : 1 + W_tag + b.1 - 1 - W_tag = b.1 := by omega
          simp [hp, ha, hb, hs]
        simp only [h0, h1, h2, funext_iff]; exact ⟨fun h _ hc => h hc, fun h hc => h hp hc⟩
      · have h0 : f ⟨0, by omega⟩ = false := by dsimp only [f, wire, runWire]; simp [hp, hF]
        rw [h0]; simp [hp]
    | mStepOff pos =>
      let f : Fin (1 + 2 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mStepOff pos) p)
      change N_eqB.eval f = 1 ↔ _; rw [hEqBE f, hite1]; dsimp only [runModSat]
      by_cases hp : pos.1 + 1 < T_buf
      · have h0 : f ⟨0, by omega⟩ = assign (.vCont pos) := by dsimp only [f, wire, runWire]; simp [hp]
        have h1 : ∀ b : Fin B_pos, f ⟨1 + b.1, by omega⟩ = assign (.vOffInc pos b) := fun b => by
          dsimp only [f, wire, runWire]
          have ha : 1 + b.1 ≠ 0 := by omega
          have hb : 1 + b.1 < 1 + B_pos := by omega
          simp [hp, ha, hb]
        have h2 : (fun b : Fin B_pos => f ⟨1 + B_pos + b.1, by omega⟩) =
            (fun b : Fin B_pos => input ⟨R * (B_pos + W_tag) + (pos.1 + 1) * (1 + W_tag + B_pos) + 1 + W_tag + b.1, by
              have h1' : (pos.1 + 1 + 1) * (1 + W_tag + B_pos) ≤ T_buf * (1 + W_tag + B_pos) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1'; unfold runTotW; omega⟩) := by
          funext b; dsimp only [f, wire, runWire]
          have ha : 1 + B_pos + b.1 ≠ 0 := by omega
          have hb : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
          have hs : 1 + B_pos + b.1 - 1 - B_pos = b.1 := by omega
          simp [hp, ha, hb, hs]
        have hEqBits : (∀ b : Fin B_pos, f ⟨1 + b.1, by omega⟩ = f ⟨1 + B_pos + b.1, by omega⟩) ↔
            bitsToNat (fun b => assign (.vOffInc pos b)) = runOffOut input ⟨pos.1 + 1, hp⟩ := by
          unfold runOffOut
          constructor
          · intro h; congr 1; funext b; rw [← h1 b, h b]; exact congrFun h2 b
          · intro h b; rw [h1 b, congrFun h2 b]; exact congrFun (bitsToNat_injective h) b
        rw [h0, hEqBits]; exact ⟨fun h _ hc => h hc, fun h hc => h hp hc⟩
      · have h0 : f ⟨0, by omega⟩ = false := by dsimp only [f, wire, runWire]; simp [hp, hF]
        rw [h0]; simp [hp]
    | mStepRem pos =>
      let f : Fin (1 + 2 * B_pos) → Bool := fun p => Sum.elim assign input (wire (.mStepRem pos) p)
      change N_eqB.eval f = 1 ↔ _; rw [hEqBE f, hite1]; dsimp only [runModSat]
      by_cases hp : pos.1 + 1 < T_buf
      · have h0 : f ⟨0, by omega⟩ = assign (.vCont pos) := by dsimp only [f, wire, runWire]; simp [hp]
        have h1 : ∀ b : Fin B_pos, f ⟨1 + b.1, by omega⟩ = assign (.vRemDec pos b) := fun b => by
          dsimp only [f, wire, runWire]
          have ha : 1 + b.1 ≠ 0 := by omega
          have hb : 1 + b.1 < 1 + B_pos := by omega
          simp [hp, ha, hb]
        have h2 : ∀ b : Fin B_pos, f ⟨1 + B_pos + b.1, by omega⟩ = assign (.vRem ⟨pos.1 + 1, hp⟩ b) := fun b => by
          dsimp only [f, wire, runWire]
          have ha : 1 + B_pos + b.1 ≠ 0 := by omega
          have hb : ¬ (1 + B_pos + b.1 < 1 + B_pos) := by omega
          have hs : 1 + B_pos + b.1 - 1 - B_pos = b.1 := by omega
          simp [hp, ha, hb, hs]
        have hEqBits : (∀ b : Fin B_pos, f ⟨1 + b.1, by omega⟩ = f ⟨1 + B_pos + b.1, by omega⟩) ↔
            bitsToNat (fun b => assign (.vRemDec pos b)) =
            bitsToNat (fun b => assign (.vRem ⟨pos.1 + 1, hp⟩ b)) := by
          constructor
          · intro h; congr 1; funext b; rw [← h1 b, h b, h2 b]
          · intro h b; rw [h1 b, h2 b]; exact congrFun (bitsToNat_injective h) b
        rw [h0, hEqBits]; exact ⟨fun h _ hc => h hc, fun h hc => h hp hc⟩
      · have h0 : f ⟨0, by omega⟩ = false := by dsimp only [f, wire, runWire]; simp [hp, hF]
        rw [h0]; simp [hp]
    | mStepNew pos =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runAct, runArity]; rw [singleVertNet_eval, hite1]
      by_cases hp : pos.1 + 1 < T_buf
      · simp only [hp, ↓reduceDIte, Fin.val_zero, ↓reduceIte, Sum.elim_inr, Fin.val_one,
          Nat.one_ne_zero, Sum.elim_inl, Fin.val_two, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
        exact ⟨fun h _ hc => h hc, fun h hc => h trivial hc⟩
      · simp [hp, hF]
    | mLastEnd =>
      dsimp only [net, runModNet, wire, runWire, runModSat, runAct, runArity]; rw [singleVertNet_eval, hite1]; simp
    | mMatch => exact runExpand_net_eval_mMatch hTpos hTB N_match hMatchE assign input hF hT
  refine ⟨h01, ⟨fun hall m => ?_, fun hall m => ?_⟩⟩
  · exact (hOne (hF_iff.mp (hall .mFalse)) (hT_iff.mp (hall .mTrue)) m).mp (hall m)
  · exact (hOne (hall .mFalse) (hall .mTrue) m).mpr (hall m)

/-- Proof of Part 4b (`runExpandFun` bound via linear scans + `matchPairsFun`). -/
private lemma runExpandFun_bound {K : Type} [Field K] (c : ℕ) (hc : 1 ≤ c)
    (C_mp C_arith κ : ℝ) (hCmp : 0 < C_mp) (hCa : 1 ≤ C_arith) (hκ : 0 < κ)
    (hMatch : ∀ N_A N_B lkey v : ℕ,
      lkey + v + 2 ≤ c * max 1 (Nat.clog 2 (N_A + N_B)) →
      let h := max 1 (Nat.clog 2 (N_A + N_B))
      let recW := 1 + lkey + v
      let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
        let actA (i : Fin N_A) : Bool := input ⟨i.1 * recW, by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyA (i : Fin N_A) : ℕ := bitsToNat fun b : Fin lkey => input ⟨i.1 * recW + 1 + b.1, by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valA (i : Fin N_A) (b : Fin v) : Bool := input ⟨i.1 * recW + 1 + lkey + b.1, by
          have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let actB (j : Fin N_B) : Bool := input ⟨(N_A + j.1) * recW, by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let keyB (j : Fin N_B) : ℕ := bitsToNat fun b : Fin lkey => input ⟨(N_A + j.1) * recW + 1 + b.1, by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        let valB (j : Fin N_B) (b : Fin v) : Bool := input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
          have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
        if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
           (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
           (∀ i : Fin N_A, actA i = true → ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
           (∀ j : Fin N_B, actB j = true → ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
        then 1 else 0
      (netVol K matchPairsFun : ℝ) ≤ C_mp * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))
    (hAdd : ∀ B : ℕ,
      let addFun : (Fin (3 * B) → Bool) → K := fun x =>
        if bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) +
           bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩) =
           bitsToNat (fun i : Fin B => x ⟨2 * B + i.1, by omega⟩) then 1 else 0
      (netVol K addFun : ℝ) ≤ C_arith * ((B + 1 : ℕ) : ℝ))
    (hLe : ∀ B : ℕ,
      let leFun : (Fin (2 * B + 1) → Bool) → K := fun x =>
        if x ⟨2 * B, by omega⟩ =
            decide (bitsToNat (fun i : Fin B => x ⟨i.1, by omega⟩) ≤
                    bitsToNat (fun i : Fin B => x ⟨B + i.1, by omega⟩))
        then 1 else 0
      (netVol K leFun : ℝ) ≤ C_arith * ((B + 1 : ℕ) : ℝ))
    (R T_buf B_pos W_tag : ℕ)
    (hTB : T_buf < 2 ^ B_pos)
    (hBW : 2 * B_pos + W_tag + 2 ≤ c * max 1 (Nat.clog 2 (R + T_buf + 1))) :
    let h : ℕ := max 1 (Nat.clog 2 (R + T_buf + 1))
    let runW : ℕ := B_pos + W_tag
    let bufW : ℕ := 1 + W_tag + B_pos
    let totW : ℕ := R * runW + T_buf * bufW
    let runExpandFun : (Fin totW → Bool) → K := fun input =>
      let len (x : Fin R) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨x.1 * runW + b.1, by
            have h1 : (x.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
      let tag (x : Fin R) (b : Fin W_tag) : Bool :=
        input ⟨x.1 * runW + B_pos + b.1, by
          have h1 : (x.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
      let act (pos : Fin T_buf) : Bool :=
        input ⟨R * runW + pos.1 * bufW, by
          have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
      let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
        input ⟨R * runW + pos.1 * bufW + 1 + b.1, by
          have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
          rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
      let offOut (pos : Fin T_buf) : ℕ :=
        bitsToNat fun b : Fin B_pos =>
          input ⟨R * runW + pos.1 * bufW + 1 + W_tag + b.1, by
            have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW := Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
      let prefSum (x : Fin R) : ℕ :=
        ∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < x.1), len x'
      let totLen : ℕ := ∑ x : Fin R, len x
      if totLen ≤ T_buf ∧
         (∀ pos : Fin T_buf,
           if hlt : pos.1 < totLen then
             act pos = true ∧
             ∃ x : Fin R, prefSum x ≤ pos.1 ∧ pos.1 < prefSum x + len x ∧
               tagOut pos = tag x ∧ offOut pos = pos.1 - prefSum x
           else
             act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧ offOut pos = 0)
      then 1 else 0
    (netVol K runExpandFun : ℝ) ≤
      (3 * C_mp + 400 * (c : ℝ) * C_arith + 400 * (c : ℝ)) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
  intro h runW bufW totW runExpandFun
  have hh : 1 ≤ h := le_max_left 1 _
  have hRT_le : R + T_buf + 1 ≤ 2 ^ h := by
    calc R + T_buf + 1 ≤ 2 ^ Nat.clog 2 (R + T_buf + 1) := Nat.le_pow_clog (by omega) _
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h1_le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hh_pos : (0 : ℝ) < (h : ℝ) := by linarith
  have h1_le_hκ : (1 : ℝ) ≤ (h : ℝ) ^ κ := Real.one_le_rpow h1_le_h (le_of_lt hκ)
  have hh_le_h1κ : (h : ℝ) ≤ (h : ℝ) ^ (1 + κ) := by
    rw [Real.rpow_add hh_pos, Real.rpow_one]; nlinarith
  -- Handle `T_buf = 0` separately
  by_cases hT0 : T_buf = 0
  · subst hT0
    let net0 : Fin R × Fin B_pos → TensorNet K 1 := fun _ =>
      singleVertNet 1 (fun a => if a 0 = false then 1 else 0)
    let wire0 : ∀ xb : Fin R × Fin B_pos, Fin 1 → Empty ⊕ Fin totW := fun ⟨x, b⟩ _ =>
      Sum.inr ⟨x.1 * runW + b.1, by
        have h1 : (x.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
    obtain ⟨N, hNt, hNe, hNsz⟩ :=
      compileTrivModNet Empty (Fin R × Fin B_pos) (fun _ => 1) net0
        (fun _ => singleVertNet_isTrivalent (by omega) _) wire0
    have hEq : N.eval = runExpandFun := by
      funext input; rw [hNe input, Fintype.sum_unique]
      have hf : ∀ (a : Empty → Bool) (xb : Fin R × Fin B_pos),
          (net0 xb).eval (fun p => Sum.elim a input (wire0 xb p)) =
          if input ⟨xb.1.1 * runW + xb.2.1, by
            have h1 : (xb.1.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : xb.1.1 + 1 ≤ R)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩ = false
          then 1 else 0 := fun _ _ => singleVertNet_eval 1 _ _
      simp_rw [hf]
      have hiff : (∀ xb : Fin R × Fin B_pos,
            input ⟨xb.1.1 * runW + xb.2.1, by
              have h1 : (xb.1.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : xb.1.1 + 1 ≤ R)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩ = false) ↔
          (∑ x : Fin R, bitsToNat fun b : Fin B_pos =>
            input ⟨x.1 * runW + b.1, by
              have h1 : (x.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
              rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩) ≤ 0 := by
        rw [Nat.le_zero, Finset.sum_eq_zero_iff]
        constructor
        · intro hall x _; exact (bitsToNat_eq_zero_iff _).mpr fun b => hall (x, b)
        · intro hall ⟨x, b⟩; exact (bitsToNat_eq_zero_iff _).mp (hall x (Finset.mem_univ x)) b
      dsimp only [runExpandFun]
      by_cases hP : ∀ xb : Fin R × Fin B_pos,
          input ⟨xb.1.1 * runW + xb.2.1, by
            have h1 : (xb.1.1 + 1) * runW ≤ R * runW := Nat.mul_le_mul_right runW (by omega : xb.1.1 + 1 ≤ R)
            rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩ = false
      · rw [Finset.prod_eq_one fun xb _ => if_pos (hP xb), if_pos ⟨hiff.mp hP, fun p => Fin.elim0 p⟩]
      · obtain ⟨xb, hxb⟩ := not_forall.mp hP
        rw [Finset.prod_eq_zero (Finset.mem_univ xb) (if_neg hxb),
            if_neg fun h => hP (hiff.mpr h.1)]
    have hMod : (∑ _xb : Fin R × Fin B_pos, 3 * (net0 _xb).size) = 6 * R * B_pos := by
      have : ∀ xb : Fin R × Fin B_pos, 3 * (net0 xb).size = 6 := fun _ => rfl
      simp_rw [this]; simp [Fintype.card_prod]; ring
    have hleN : netVol K runExpandFun ≤ 6 * R * B_pos + R * runW := by
      calc netVol K runExpandFun ≤ N.size := netVol_le_of_exists N hNt hEq
        _ ≤ 6 * R * B_pos + 0 + totW := by rw [← hMod]; exact hNsz
        _ = 6 * R * B_pos + R * runW := by dsimp only [totW]; simp
    have hnat : 6 * R * B_pos + R * runW ≤ 10 * 2 ^ h * (c * h) := by
      have hR : R ≤ 2 ^ h := by omega
      have hB : 6 * B_pos + runW ≤ 10 * (c * h) := by dsimp only [runW, h] at *; omega
      calc 6 * R * B_pos + R * runW = R * (6 * B_pos + runW) := by ring
        _ ≤ 2 ^ h * (10 * (c * h)) := Nat.mul_le_mul hR hB
        _ = 10 * 2 ^ h * (c * h) := by ring
    have hRle : (netVol K runExpandFun : ℝ) ≤ 10 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
      have : ((10 * 2 ^ h * (c * h) : ℕ) : ℝ) = 10 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
        push_cast; ring
      rw [← this]; exact_mod_cast le_trans hleN hnat
    have h1 : 10 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ≤ 400 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
      have hnn : (0 : ℝ) ≤ (c : ℝ) * (2 ^ h : ℝ) := by positivity
      have hA : 10 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ≤ 10 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
        have := mul_le_mul_of_nonneg_left hh_le_h1κ (by positivity : (0 : ℝ) ≤ 10 * (c : ℝ) * (2 ^ h : ℝ))
        linarith
      have hB : (0 : ℝ) ≤ (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ (3 * C_mp + 400 * (c : ℝ) * C_arith) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
    linarith
  -- Main case: `1 ≤ T_buf`
  have hTpos : 1 ≤ T_buf := Nat.pos_of_ne_zero hT0
  have hBpos : 1 ≤ B_pos := by
    by_contra h0; have : B_pos = 0 := by omega
    rw [this] at hTB; simp at hTB; omega
  let addF : (Fin (3 * B_pos) → Bool) → K := fun x =>
    if bitsToNat (fun i : Fin B_pos => x ⟨i.1, by omega⟩) +
       bitsToNat (fun i : Fin B_pos => x ⟨B_pos + i.1, by omega⟩) =
       bitsToNat (fun i : Fin B_pos => x ⟨2 * B_pos + i.1, by omega⟩) then 1 else 0
  let leF : (Fin (2 * B_pos + 1) → Bool) → K := fun x =>
    if x ⟨2 * B_pos, by omega⟩ =
        decide (bitsToNat (fun i : Fin B_pos => x ⟨i.1, by omega⟩) ≤
                bitsToNat (fun i : Fin B_pos => x ⟨B_pos + i.1, by omega⟩))
    then 1 else 0
  let N_BM : ℕ := T_buf + 1
  let lkeyM : ℕ := B_pos
  let vM : ℕ := B_pos + W_tag
  let recWM : ℕ := 1 + lkeyM + vM
  have hM_eq : max 1 (Nat.clog 2 (R + N_BM)) = h := rfl
  let matchF : (Fin ((R + N_BM) * recWM) → Bool) → K := fun input =>
    let actA (i : Fin R) : Bool := input ⟨i.1 * recWM, by
      have h1 : (i.1 + 1) * recWM ≤ (R + N_BM) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
    let keyA (i : Fin R) : ℕ := bitsToNat fun b : Fin lkeyM => input ⟨i.1 * recWM + 1 + b.1, by
      have h1 : (i.1 + 1) * recWM ≤ (R + N_BM) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
    let valA (i : Fin R) (b : Fin vM) : Bool := input ⟨i.1 * recWM + 1 + lkeyM + b.1, by
      have h1 : (i.1 + 1) * recWM ≤ (R + N_BM) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
    let actB (j : Fin N_BM) : Bool := input ⟨(R + j.1) * recWM, by
      have h1 : (R + j.1 + 1) * recWM ≤ (R + N_BM) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
    let keyB (j : Fin N_BM) : ℕ := bitsToNat fun b : Fin lkeyM => input ⟨(R + j.1) * recWM + 1 + b.1, by
      have h1 : (R + j.1 + 1) * recWM ≤ (R + N_BM) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
    let valB (j : Fin N_BM) (b : Fin vM) : Bool := input ⟨(R + j.1) * recWM + 1 + lkeyM + b.1, by
      have h1 : (R + j.1 + 1) * recWM ≤ (R + N_BM) * recWM := Nat.mul_le_mul_right recWM (by omega)
      rw [Nat.add_mul, one_mul] at h1; dsimp only [recWM] at h1 ⊢; omega⟩
    if (∀ i₁ i₂ : Fin R, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
       (∀ j₁ j₂ : Fin N_BM, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
       (∀ i : Fin R, actA i = true → ∃ j : Fin N_BM, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
       (∀ j : Fin N_BM, actB j = true → ∃ i : Fin R, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
    then 1 else 0
  obtain ⟨N_add, hAddT, hAddE, hAddSz⟩ := netVol_exists_optimal addF
  obtain ⟨N_le, hLeT, hLeE, hLeSz⟩ := netVol_exists_optimal leF
  obtain ⟨N_match, hMatchT, hMatchE, hMatchSz⟩ := netVol_exists_optimal matchF
  obtain ⟨N_eqZ, hEqZT, hEqZE, hEqZSz⟩ := eqZeroBitNet_exists (K := K) B_pos
  obtain ⟨N_zpT, hZpTT, hZpTE, hZpTSz⟩ := condZeroPinNet_exists (K := K) W_tag
  obtain ⟨N_zpB, hZpBT, hZpBE, hZpBSz⟩ := condZeroPinNet_exists (K := K) B_pos
  obtain ⟨N_eqT, hEqTT, hEqTE, hEqTSz⟩ := condEqVecNet_exists (K := K) W_tag
  obtain ⟨N_eqB, hEqBT, hEqBE, hEqBSz⟩ := condEqVecNet_exists (K := K) B_pos
  let net := runModNet (R := R) (T_buf := T_buf) (B_pos := B_pos) (W_tag := W_tag)
    N_add N_le N_match N_eqZ N_zpT N_zpB N_eqT N_eqB
  let wire := runWire R T_buf B_pos W_tag hTpos
  have hTriv : ∀ m : RunMod R T_buf B_pos, (net m).isTrivalent := fun m => by
    cases m <;> dsimp only [net, runModNet, runArity] <;> first
      | exact singleVertNet_isTrivalent (by omega) _
      | exact hAddT | exact hLeT | exact hMatchT | exact hEqZT
      | exact hZpTT | exact hZpBT | exact hEqTT | exact hEqBT
  obtain ⟨N, hNt, hNe, hNsz⟩ :=
    compileTrivModNet (RunVar R T_buf B_pos) (RunMod R T_buf B_pos)
      (runArity R T_buf B_pos W_tag) net hTriv wire
  have hEq : N.eval = runExpandFun := by
    funext input; rw [hNe input]
    have hprod : ∀ assign : RunVar R T_buf B_pos → Bool,
        (∏ m : RunMod R T_buf B_pos, (net m).eval (fun p => Sum.elim assign input (wire m p))) =
        if assign = runGood input then runExpandFun input else 0 := by
      intro assign
      obtain ⟨h01, hNetIff⟩ := runExpand_net_eval_iff hTpos hTB hBpos
        N_add (fun x => congrFun hAddE x)
        N_le (fun x => congrFun hLeE x)
        N_match (fun x => congrFun hMatchE x)
        N_eqZ hEqZE N_zpT hZpTE N_zpB hZpBE N_eqT hEqTE N_eqB hEqBE assign input
      rw [prod_eq_ite_of_zero_or_one _ h01]
      have hAllIff := hNetIff.trans (runExpand_comb_iff hTpos hTB assign input)
      by_cases hg : assign = runGood input
      · rw [if_pos hg]
        have hrc : runExpandFun input = if runSpecCond input then 1 else 0 := by
          by_cases hc : runSpecCond input
          · rw [if_pos hc]; dsimp only [runExpandFun]; exact if_pos hc
          · rw [if_neg hc]; dsimp only [runExpandFun]; exact if_neg hc
        rw [hrc]
        by_cases hcond : runSpecCond input
        · rw [if_pos (hAllIff.mpr ⟨hg, hcond⟩), if_pos hcond]
        · rw [if_neg (fun h => hcond (hAllIff.mp h).2), if_neg hcond]
      · rw [if_neg hg, if_neg (fun h => hg (hAllIff.mp h).1)]
    simp_rw [hprod]
    exact sum_ite_eq_val (runGood input) (runExpandFun input)
  -- Volume bound
  have hS_nat : netVol K runExpandFun ≤
      (∑ m : RunMod R T_buf B_pos, 3 * (net m).size) +
      Fintype.card (RunVar R T_buf B_pos) + totW :=
    le_trans (netVol_le_of_exists N hNt hEq) hNsz
  have hCardInt : Fintype.card (RunVar R T_buf B_pos) =
      2 + (R + 1) * B_pos + 2 * R + 3 * T_buf * B_pos + 5 * T_buf := by
    rw [Fintype.card_congr (runVarEquiv R T_buf B_pos)]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod]
    ring
  have hModSum : (∑ m : RunMod R T_buf B_pos, 3 * (net m).size) ≤
      3 * netVol K matchF +
      (3 * R + 6 * T_buf) * netVol K addF +
      (3 + 6 * T_buf) * netVol K leF +
      6 * B_pos + 54 * R * (B_pos + 1) + 9 * R +
      T_buf * (216 * (B_pos + 1) + 81 * (W_tag + 1) + 45) + 30 := by
    rw [Fintype.sum_equiv (runModEquiv R T_buf B_pos)
      (fun m => 3 * (net m).size)
      (fun y => 3 * (net ((runModEquiv R T_buf B_pos).symm y)).size)
      (fun m => by cases m <;> rfl)]
    rw [Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, Fintype.sum_sum_type]
    dsimp only [runModEquiv, Equiv.coe_fn_symm_mk]
    simp only [Fintype.sum_unique]
    have hF : 3 * (net .mFalse).size = 6 := rfl
    have hT : 3 * (net .mTrue).size = 6 := rfl
    have hFS : 3 * (net .mFirstStart).size = 9 := rfl
    have hLE : 3 * (net .mLastEnd).size = 9 := rfl
    have hTL : 3 * (net .mTotLe).size = 3 * netVol K leF := congrArg (3 * ·) hLeSz
    have hMT : 3 * (net .mMatch).size = 3 * netVol K matchF := congrArg (3 * ·) hMatchSz
    have s_p0 : (∑ b : Fin B_pos, 3 * (net (.mPrefZero b)).size) = 6 * B_pos := by
      have : ∀ b : Fin B_pos, 3 * (net (.mPrefZero b)).size = 6 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s_pa : (∑ x : Fin R, 3 * (net (.mPrefAdd x)).size) = 3 * R * netVol K addF := by
      have : ∀ x : Fin R, 3 * (net (.mPrefAdd x)).size = 3 * netVol K addF := fun _ => congrArg (3 * ·) hAddSz
      simp_rw [this]; simp; ring
    have s_lz : (∑ x : Fin R, 3 * (net (.mLenZero x)).size) ≤ 54 * R * (B_pos + 1) := by
      calc (∑ x : Fin R, 3 * (net (.mLenZero x)).size) ≤ ∑ _x : Fin R, (54 * (B_pos + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_eqZ.size ≤ _; omega
        _ = 54 * R * (B_pos + 1) := by simp; ring
    have s_lp : (∑ x : Fin R, 3 * (net (.mLenPos x)).size) = 9 * R := by
      have : ∀ x : Fin R, 3 * (net (.mLenPos x)).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s_pl : (∑ p : Fin T_buf, 3 * (net (.mPosLt p)).size) = 3 * T_buf * netVol K leF := by
      have : ∀ p : Fin T_buf, 3 * (net (.mPosLt p)).size = 3 * netVol K leF := fun _ => congrArg (3 * ·) hLeSz
      simp_rw [this]; simp; ring
    have s_ae : (∑ p : Fin T_buf, 3 * (net (.mActEq p)).size) = 9 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mActEq p)).size = 9 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s_zt : (∑ p : Fin T_buf, 3 * (net (.mZeroTag p)).size) ≤ T_buf * (36 * (W_tag + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (36 * (W_tag + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_zpT.size ≤ _; omega
        _ = _ := by simp
    have s_zo : (∑ p : Fin T_buf, 3 * (net (.mZeroOff p)).size) ≤ T_buf * (36 * (B_pos + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (36 * (B_pos + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_zpB.size ≤ _; omega
        _ = _ := by simp
    have s_zr : (∑ p : Fin T_buf, 3 * (net (.mZeroRem p)).size) ≤ T_buf * (36 * (B_pos + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (36 * (B_pos + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_zpB.size ≤ _; omega
        _ = _ := by simp
    have s_ra : (∑ p : Fin T_buf, 3 * (net (.mRemAdd p)).size) = 3 * T_buf * netVol K addF := by
      have : ∀ p : Fin T_buf, 3 * (net (.mRemAdd p)).size = 3 * netVol K addF := fun _ => congrArg (3 * ·) hAddSz
      simp_rw [this]; simp; ring
    have s_oa : (∑ p : Fin T_buf, 3 * (net (.mOffAdd p)).size) = 3 * T_buf * netVol K addF := by
      have : ∀ p : Fin T_buf, 3 * (net (.mOffAdd p)).size = 3 * netVol K addF := fun _ => congrArg (3 * ·) hAddSz
      simp_rw [this]; simp; ring
    have s_oz : (∑ p : Fin T_buf, 3 * (net (.mOffZero p)).size) ≤ T_buf * (54 * (B_pos + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (54 * (B_pos + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_eqZ.size ≤ _; omega
        _ = _ := by simp
    have s_rg : (∑ p : Fin T_buf, 3 * (net (.mRemGt1 p)).size) = 3 * T_buf * netVol K leF := by
      have : ∀ p : Fin T_buf, 3 * (net (.mRemGt1 p)).size = 3 * netVol K leF := fun _ => congrArg (3 * ·) hLeSz
      simp_rw [this]; simp; ring
    have s_co : (∑ p : Fin T_buf, 3 * (net (.mCont p)).size) = 12 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mCont p)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s_is : (∑ p : Fin T_buf, 3 * (net (.mIsStart p)).size) = 12 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mIsStart p)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    have s_st : (∑ p : Fin T_buf, 3 * (net (.mStepTag p)).size) ≤ T_buf * (45 * (W_tag + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (45 * (W_tag + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_eqT.size ≤ _; omega
        _ = _ := by simp
    have s_so : (∑ p : Fin T_buf, 3 * (net (.mStepOff p)).size) ≤ T_buf * (45 * (B_pos + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (45 * (B_pos + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_eqB.size ≤ _; omega
        _ = _ := by simp
    have s_sr : (∑ p : Fin T_buf, 3 * (net (.mStepRem p)).size) ≤ T_buf * (45 * (B_pos + 1)) := by
      calc _ ≤ ∑ _p : Fin T_buf, (45 * (B_pos + 1)) :=
            Finset.sum_le_sum fun _ _ => by change 3 * N_eqB.size ≤ _; omega
        _ = _ := by simp
    have s_sn : (∑ p : Fin T_buf, 3 * (net (.mStepNew p)).size) = 12 * T_buf := by
      have : ∀ p : Fin T_buf, 3 * (net (.mStepNew p)).size = 12 := fun _ => rfl
      simp_rw [this]; simp [Nat.mul_comm]
    rw [hF, hT, hFS, hLE, hTL, hMT, s_p0, s_pa, s_lp, s_pl, s_ae, s_ra, s_oa, s_rg, s_co, s_is, s_sn]
    refine le_trans (Nat.add_le_add
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add_left (Nat.add_le_add_right s_lz _) _) _) _) _) _)
      (Nat.add_le_add_left (Nat.add_le_add_left
        (Nat.add_le_add s_zt (Nat.add_le_add s_zo (Nat.add_le_add s_zr
          (Nat.add_le_add_left (Nat.add_le_add_left
            (Nat.add_le_add s_oz
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
                (Nat.add_le_add s_st (Nat.add_le_add s_so (Nat.add_le_add_right s_sr _))) _) _) _))
            _) _)
          ))) _) _))
      (le_of_eq (by ring))
  -- Combine into the final ℝ bound
  have hMatchR : (netVol K matchF : ℝ) ≤ C_mp * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have hlvM : lkeyM + vM + 2 ≤ c * max 1 (Nat.clog 2 (R + N_BM)) := by
      rw [hM_eq]; dsimp only [lkeyM, vM, h] at *; omega
    have hM := hMatch R N_BM lkeyM vM hlvM
    simpa only [hM_eq] using hM
  have hAddR : (netVol K addF : ℝ) ≤ C_arith * ((B_pos + 1 : ℕ) : ℝ) := hAdd B_pos
  have hLeR : (netVol K leF : ℝ) ≤ C_arith * ((B_pos + 1 : ℕ) : ℝ) := hLe B_pos
  have hBW' : 2 * B_pos + W_tag + 2 ≤ c * h := hBW
  have hB1_le : B_pos + 1 ≤ c * h := by omega
  have hRT2h : R + T_buf + 1 ≤ 2 ^ h := hRT_le
  have hRemNat :
      6 * B_pos + 54 * R * (B_pos + 1) + 9 * R +
      T_buf * (216 * (B_pos + 1) + 81 * (W_tag + 1) + 45) + 30 +
      (2 + (R + 1) * B_pos + 2 * R + 3 * T_buf * B_pos + 5 * T_buf) + totW ≤
      350 * 2 ^ h * (c * h) := by
    have hsplit : 6 * B_pos + 54 * R * (B_pos + 1) + 9 * R +
        T_buf * (216 * (B_pos + 1) + 81 * (W_tag + 1) + 45) + 30 +
        (2 + (R + 1) * B_pos + 2 * R + 3 * T_buf * B_pos + 5 * T_buf) + totW =
        R * (56 * B_pos + W_tag + 65) + T_buf * (220 * B_pos + 82 * W_tag + 348) +
        (7 * B_pos + 32) := by dsimp only [totW, runW, bufW]; ring
    rw [hsplit]
    have h1 : R * (56 * B_pos + W_tag + 65) ≤ R * (200 * (c * h)) :=
      Nat.mul_le_mul_left R (by omega)
    have h2 : T_buf * (220 * B_pos + 82 * W_tag + 348) ≤ T_buf * (200 * (c * h)) :=
      Nat.mul_le_mul_left T_buf (by omega)
    have h3 : 7 * B_pos + 32 ≤ 1 * (200 * (c * h)) := by omega
    have h4 : R * (200 * (c * h)) + T_buf * (200 * (c * h)) + 1 * (200 * (c * h)) =
        (R + T_buf + 1) * (200 * (c * h)) := by ring
    have h5 : (R + T_buf + 1) * (200 * (c * h)) ≤ 2 ^ h * (200 * (c * h)) :=
      Nat.mul_le_mul_right _ hRT2h
    have h6 : 2 ^ h * (200 * (c * h)) ≤ 350 * 2 ^ h * (c * h) := by
      have : 350 * 2 ^ h * (c * h) = 2 ^ h * (350 * (c * h)) := by ring
      rw [this]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have hNatAll : netVol K runExpandFun ≤
      3 * netVol K matchF + (6 * 2 ^ h) * netVol K addF + (6 * 2 ^ h) * netVol K leF +
      350 * 2 ^ h * (c * h) := by
    have hA1 : 3 * R + 6 * T_buf ≤ 6 * 2 ^ h := by omega
    have hL1 : 3 + 6 * T_buf ≤ 6 * 2 ^ h := by omega
    have hA2 := Nat.mul_le_mul_right (netVol K addF) hA1
    have hL2 := Nat.mul_le_mul_right (netVol K leF) hL1
    rw [hCardInt] at hS_nat
    omega
  have hRealAll : (netVol K runExpandFun : ℝ) ≤
      3 * (netVol K matchF : ℝ) +
      6 * (2 ^ h : ℝ) * (netVol K addF : ℝ) +
      6 * (2 ^ h : ℝ) * (netVol K leF : ℝ) +
      350 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by
    have hcast : ((3 * netVol K matchF + (6 * 2 ^ h) * netVol K addF + (6 * 2 ^ h) * netVol K leF +
        350 * 2 ^ h * (c * h) : ℕ) : ℝ) =
        3 * (netVol K matchF : ℝ) +
        6 * (2 ^ h : ℝ) * (netVol K addF : ℝ) +
        6 * (2 ^ h : ℝ) * (netVol K leF : ℝ) +
        350 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) := by push_cast; ring
    rw [← hcast]; exact_mod_cast hNatAll
  have hB1R : ((B_pos + 1 : ℕ) : ℝ) ≤ (c : ℝ) * (h : ℝ) := by exact_mod_cast hB1_le
  have hAddB : 6 * (2 ^ h : ℝ) * (netVol K addF : ℝ) ≤
      6 * (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have h1 : (netVol K addF : ℝ) ≤ C_arith * ((c : ℝ) * (h : ℝ)) :=
      le_trans hAddR (mul_le_mul_of_nonneg_left hB1R (by positivity))
    have h2 : 6 * (2 ^ h : ℝ) * (netVol K addF : ℝ) ≤ 6 * (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * (2 ^ h : ℝ))
      linarith
    have h3 := mul_le_mul_of_nonneg_left hh_le_h1κ (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) * C_arith * (2 ^ h : ℝ))
    linarith
  have hLeB : 6 * (2 ^ h : ℝ) * (netVol K leF : ℝ) ≤
      6 * (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have h1 : (netVol K leF : ℝ) ≤ C_arith * ((c : ℝ) * (h : ℝ)) :=
      le_trans hLeR (mul_le_mul_of_nonneg_left hB1R (by positivity))
    have h2 : 6 * (2 ^ h : ℝ) * (netVol K leF : ℝ) ≤ 6 * (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * (2 ^ h : ℝ))
      linarith
    have h3 := mul_le_mul_of_nonneg_left hh_le_h1κ (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) * C_arith * (2 ^ h : ℝ))
    linarith
  have hRemR : 350 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ≤
      400 * (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    have h1 := mul_le_mul_of_nonneg_left hh_le_h1κ (by positivity : (0 : ℝ) ≤ 350 * (c : ℝ) * (2 ^ h : ℝ))
    have h2 : (0 : ℝ) ≤ (c : ℝ) * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
    linarith
  have hEx : (0 : ℝ) ≤ (c : ℝ) * C_arith * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by positivity
  linarith

end SimpleOmega94.Step2Gadgets

/-! ## Final Assembly: Top-level `theorem solution` -/

open SimpleOmega94

theorem solution
    (p : ℕ) [Fact (Nat.Prime p)]
    (hWide : ∀ ζ : ℝ, 0 < ζ →
      ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
        ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
          (netVol (ZMod p) (tagFun (ZMod p) h w) : ℝ) ≤
            C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
      ((∀ c : ℕ, 1 ≤ c →
          ∃ C_s : ℝ, 0 < C_s ∧
            ∀ (K : Type) [Field K], (ZMod p →+* K) →
              ∀ h lkey v : ℕ, 1 ≤ h → lkey + v ≤ c * h →
                (netVol K (sortFun K h lkey v) : ℝ) ≤
                  C_s * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
       (∃ C_pr : ℝ, 0 < C_pr ∧
          ∀ (K : Type) [Field K], (ZMod p →+* K) →
            ∀ h W_pay : ℕ, 1 ≤ h → 1 ≤ W_pay →
              let permRouteFun : (Fin (2 ^ h * (h + 2 * W_pay)) → Bool) → K := fun input =>
                let tag (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
                  ⟨bitsToNat (fun b : Fin h => input (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
                    bitsToNat_lt _⟩
                let srcPay (i : Fin (2 ^ h)) (b : Fin W_pay) : Bool :=
                  input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))
                let dstPay (j : Fin (2 ^ h)) (b : Fin W_pay) : Bool :=
                  input (finProdFinEquiv (j, ⟨h + W_pay + b.1, by omega⟩))
                if Function.Bijective tag ∧ ∀ i : Fin (2 ^ h), dstPay (tag i) = srcPay i
                then 1 else 0
              (netVol K permRouteFun : ℝ) ≤
                C_pr * (2 ^ h : ℝ) * ((W_pay + h : ℕ) : ℝ) * (h : ℝ) ^ κ)) ∧
      (∀ c : ℕ, 1 ≤ c →
        ∃ C_mp : ℝ, 0 < C_mp ∧
          ∀ (K : Type) [Field K], (ZMod p →+* K) →
            ∀ (N_A N_B lkey v : ℕ),
              let h : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
              lkey + v + 2 ≤ c * h →
              let recW : ℕ := 1 + lkey + v
              let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
                let actA (i : Fin N_A) : Bool :=
                  input ⟨i.1 * recW, by
                    have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let keyA (i : Fin N_A) : ℕ :=
                  bitsToNat fun b : Fin lkey =>
                    input ⟨i.1 * recW + 1 + b.1, by
                      have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                        Nat.mul_le_mul_right recW (by omega)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let valA (i : Fin N_A) (b : Fin v) : Bool :=
                  input ⟨i.1 * recW + 1 + lkey + b.1, by
                    have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let actB (j : Fin N_B) : Bool :=
                  input ⟨(N_A + j.1) * recW, by
                    have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let keyB (j : Fin N_B) : ℕ :=
                  bitsToNat fun b : Fin lkey =>
                    input ⟨(N_A + j.1) * recW + 1 + b.1, by
                      have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                        Nat.mul_le_mul_right recW (by omega)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                let valB (j : Fin N_B) (b : Fin v) : Bool :=
                  input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
                    have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW :=
                      Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
                if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
                   (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
                   (∀ i : Fin N_A, actA i = true →
                     ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
                   (∀ j : Fin N_B, actB j = true →
                     ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
                then 1 else 0
              (netVol K matchPairsFun : ℝ) ≤
                C_mp * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ)) ∧
      (∃ C_fg : ℕ, 1 ≤ C_fg ∧
        ∀ (K : Type) [Field K] (H G_blk C_cand B_leaf B_blk B_glob L_c : ℕ),
          B_leaf ≤ B_blk → B_blk ≤ B_glob →
          G_blk * (2 ^ B_leaf - 1) < 2 ^ B_blk →
          H * (G_blk * (2 ^ B_leaf - 1)) < 2 ^ B_glob →
          let totIn : ℕ := C_cand * H * G_blk * B_leaf + B_glob + L_c
          let twoLevelFirstGoodFun : (Fin totIn → Bool) → K := fun input =>
            let contrib (c : Fin C_cand) (v : Fin H) (g : Fin G_blk) : ℕ :=
              bitsToNat fun b : Fin B_leaf =>
                input ⟨((c.1 * H + v.1) * G_blk + g.1) * B_leaf + b.1, by
                  have h1 : c.1 * H + v.1 + 1 ≤ C_cand * H := by
                    have := Nat.mul_le_mul_right H (by omega : c.1 + 1 ≤ C_cand)
                    rw [Nat.add_mul, one_mul] at this; omega
                  have h2 : (c.1 * H + v.1) * G_blk + g.1 + 1 ≤ C_cand * H * G_blk := by
                    have := Nat.mul_le_mul_right G_blk h1
                    rw [Nat.add_mul, one_mul] at this; omega
                  have h3 : (((c.1 * H + v.1) * G_blk + g.1) + 1) * B_leaf ≤
                      C_cand * H * G_blk * B_leaf := Nat.mul_le_mul_right B_leaf h2
                  rw [Nat.add_mul, one_mul] at h3; dsimp only [totIn]; omega⟩
            let bound : ℕ :=
              bitsToNat fun b : Fin B_glob =>
                input ⟨C_cand * H * G_blk * B_leaf + b.1, by dsimp only [totIn]; omega⟩
            let idx : ℕ :=
              bitsToNat fun b : Fin L_c =>
                input ⟨C_cand * H * G_blk * B_leaf + B_glob + b.1, by dsimp only [totIn]; omega⟩
            let isGood (c : Fin C_cand) : Prop :=
              (∑ v : Fin H, ∑ g : Fin G_blk, contrib c v g) ≤ bound
            if hlt : idx < C_cand then
              if isGood ⟨idx, hlt⟩ ∧ ∀ c' : Fin C_cand, c'.1 < idx → ¬ isGood c' then 1 else 0
            else 0
          netVol K twoLevelFirstGoodFun ≤
            C_fg * (C_cand * (H * G_blk * (B_blk + 1) + H * (B_glob + 1)) +
              (C_cand + 1) * (L_c + 1) + B_glob + 1)) ∧
      ((∃ C_pi : ℕ, 1 ≤ C_pi ∧
          ∀ (K : Type) [Field K] (N_t B_own : ℕ),
            let slotW : ℕ := 1 + B_own
            let prefixIncFun : (Fin (N_t * slotW) → Bool) → K := fun input =>
              let act (i : Fin N_t) : Bool :=
                input ⟨i.1 * slotW, by
                  have h1 : (i.1 + 1) * slotW ≤ N_t * slotW :=
                    Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
              let owner (i : Fin N_t) : ℕ :=
                bitsToNat fun b : Fin B_own =>
                  input ⟨i.1 * slotW + 1 + b.1, by
                    have h1 : (i.1 + 1) * slotW ≤ N_t * slotW :=
                      Nat.mul_le_mul_right slotW (by omega : i.1 + 1 ≤ N_t)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [slotW] at h1 ⊢; omega⟩
              if ∀ (i : Fin N_t) (hi : i.1 + 1 < N_t),
                  act ⟨i.1 + 1, hi⟩ = true →
                    act i = true ∧ owner i < owner ⟨i.1 + 1, hi⟩
              then 1 else 0
            netVol K prefixIncFun ≤ C_pi * (N_t + 1) * (B_own + 1)) ∧
       (∀ c : ℕ, 1 ≤ c →
          ∃ C_re : ℝ, 0 < C_re ∧
            ∀ (K : Type) [Field K], (ZMod p →+* K) →
              ∀ (R T_buf B_pos W_tag : ℕ),
                T_buf < 2 ^ B_pos →
                let h : ℕ := max 1 (Nat.clog 2 (R + T_buf + 1))
                2 * B_pos + W_tag + 2 ≤ c * h →
                let runW : ℕ := B_pos + W_tag
                let bufW : ℕ := 1 + W_tag + B_pos
                let totW : ℕ := R * runW + T_buf * bufW
                let runExpandFun : (Fin totW → Bool) → K := fun input =>
                  let len (x : Fin R) : ℕ :=
                    bitsToNat fun b : Fin B_pos =>
                      input ⟨x.1 * runW + b.1, by
                        have h1 : (x.1 + 1) * runW ≤ R * runW :=
                          Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
                        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
                  let tag (x : Fin R) (b : Fin W_tag) : Bool :=
                    input ⟨x.1 * runW + B_pos + b.1, by
                      have h1 : (x.1 + 1) * runW ≤ R * runW :=
                        Nat.mul_le_mul_right runW (by omega : x.1 + 1 ≤ R)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, runW] at h1 ⊢; omega⟩
                  let act (pos : Fin T_buf) : Bool :=
                    input ⟨R * runW + pos.1 * bufW, by
                      have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                        Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
                  let tagOut (pos : Fin T_buf) (b : Fin W_tag) : Bool :=
                    input ⟨R * runW + pos.1 * bufW + 1 + b.1, by
                      have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                        Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
                      rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
                  let offOut (pos : Fin T_buf) : ℕ :=
                    bitsToNat fun b : Fin B_pos =>
                      input ⟨R * runW + pos.1 * bufW + 1 + W_tag + b.1, by
                        have h1 : (pos.1 + 1) * bufW ≤ T_buf * bufW :=
                          Nat.mul_le_mul_right bufW (by omega : pos.1 + 1 ≤ T_buf)
                        rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, bufW] at h1 ⊢; omega⟩
                  let prefSum (x : Fin R) : ℕ :=
                    ∑ x' ∈ Finset.univ.filter (fun x' : Fin R => x'.1 < x.1), len x'
                  let totLen : ℕ := ∑ x : Fin R, len x
                  if totLen ≤ T_buf ∧
                     (∀ pos : Fin T_buf,
                       if hlt : pos.1 < totLen then
                         act pos = true ∧
                         ∃ x : Fin R, prefSum x ≤ pos.1 ∧ pos.1 < prefSum x + len x ∧
                           tagOut pos = tag x ∧ offOut pos = pos.1 - prefSum x
                       else
                         act pos = false ∧ (∀ b : Fin W_tag, tagOut pos b = false) ∧
                           offOut pos = 0)
                  then 1 else 0
                (netVol K runExpandFun : ℝ) ≤
                  C_re * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ))) := by
  obtain ⟨κ, hκ0, hκ1, hSortTag, _⟩ := sorting_and_batched_lookup (ZMod p) hWide
  obtain ⟨C_arith, hCa, hArith⟩ := (compression_prep).2.2.2.1
  have hSortAll : ∀ c : ℕ, 1 ≤ c →
      ∃ C_s : ℝ, 0 < C_s ∧
        ∀ (K : Type) [Field K], (ZMod p →+* K) →
          ∀ h lkey v : ℕ, 1 ≤ h → lkey + v ≤ c * h →
            (netVol K (sortFun K h lkey v) : ℝ) ≤ C_s * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    intro c hc
    obtain ⟨C_s, hCs, hB⟩ := hSortTag c hc
    refine ⟨C_s, hCs, fun K _ ι h lkey v hh hlv => ?_⟩
    have hbc : (netVol K (sortFun K h lkey v) : ℝ) ≤ (netVol (ZMod p) (sortFun (ZMod p) h lkey v) : ℝ) := by
      exact_mod_cast Step2Gadgets.sortFun_baseChange ι h lkey v
    exact le_trans hbc ((hB h hh).2 lkey v hlv)
  have hMatchAll : ∀ c : ℕ, 1 ≤ c →
      ∃ C_mp : ℝ, 0 < C_mp ∧
        ∀ (K : Type) [Field K], (ZMod p →+* K) →
          ∀ (N_A N_B lkey v : ℕ),
            let h : ℕ := max 1 (Nat.clog 2 (N_A + N_B))
            lkey + v + 2 ≤ c * h →
            let recW : ℕ := 1 + lkey + v
            let matchPairsFun : (Fin ((N_A + N_B) * recW) → Bool) → K := fun input =>
              let actA (i : Fin N_A) : Bool :=
                input ⟨i.1 * recW, by
                  have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
              let keyA (i : Fin N_A) : ℕ :=
                bitsToNat fun b : Fin lkey =>
                  input ⟨i.1 * recW + 1 + b.1, by
                    have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
              let valA (i : Fin N_A) (b : Fin v) : Bool :=
                input ⟨i.1 * recW + 1 + lkey + b.1, by
                  have h1 : (i.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
              let actB (j : Fin N_B) : Bool :=
                input ⟨(N_A + j.1) * recW, by
                  have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
              let keyB (j : Fin N_B) : ℕ :=
                bitsToNat fun b : Fin lkey =>
                  input ⟨(N_A + j.1) * recW + 1 + b.1, by
                    have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
              let valB (j : Fin N_B) (b : Fin v) : Bool :=
                input ⟨(N_A + j.1) * recW + 1 + lkey + b.1, by
                  have h1 : (N_A + j.1 + 1) * recW ≤ (N_A + N_B) * recW := Nat.mul_le_mul_right recW (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [recW] at h1 ⊢; omega⟩
              if (∀ i₁ i₂ : Fin N_A, actA i₁ = true → actA i₂ = true → keyA i₁ = keyA i₂ → i₁ = i₂) ∧
                 (∀ j₁ j₂ : Fin N_B, actB j₁ = true → actB j₂ = true → keyB j₁ = keyB j₂ → j₁ = j₂) ∧
                 (∀ i : Fin N_A, actA i = true →
                   ∃ j : Fin N_B, actB j = true ∧ keyB j = keyA i ∧ valB j = valA i) ∧
                 (∀ j : Fin N_B, actB j = true →
                   ∃ i : Fin N_A, actA i = true ∧ keyA i = keyB j ∧ valA i = valB j)
              then 1 else 0
            (netVol K matchPairsFun : ℝ) ≤ C_mp * (2 ^ h : ℝ) * (h : ℝ) ^ (1 + κ) := by
    intro c hc
    obtain ⟨C_s, hCs, hSortC⟩ := hSortAll c hc
    refine ⟨3 * C_s + 200 * (c : ℝ) * (C_arith : ℝ) + 200 * (c : ℝ), by positivity, ?_⟩
    intro K _ ι N_A N_B lkey v h hlv
    have hCaR : (1 : ℝ) ≤ (C_arith : ℝ) := by exact_mod_cast hCa
    exact Step2Gadgets.matchPairsFun_bound c hc C_s (C_arith : ℝ) κ hCs hCaR hκ0
      (fun h lkey v hh hlv' => hSortC K ι h lkey v hh hlv')
      (fun B => by exact_mod_cast (hArith K).2.1 B)
      N_A N_B lkey v hlv
  refine ⟨κ, hκ0, hκ1, ⟨hSortAll, ?_⟩, hMatchAll, ?_, ?_, ?_⟩
  · -- Part 1b: `permRouteFun`
    obtain ⟨C_1, hC1, hTag1⟩ := hSortTag 1 le_rfl
    refine ⟨3 * C_1 + 10, by linarith, fun K _ ι h W_pay hh hW => ?_⟩
    refine Step2Gadgets.permRouteFun_bound C_1 κ hC1 hκ0 (fun h' hh' => ?_) h W_pay hh hW
    have hbc : (netVol K (tagFun K h' h') : ℝ) ≤ (netVol (ZMod p) (tagFun (ZMod p) h' h') : ℝ) := by
      exact_mod_cast Step2Gadgets.tagFun_baseChange ι h' h'
    exact le_trans hbc ((hTag1 h' hh').1 h' (by omega))
  · -- Part 3: `twoLevelFirstGoodFun`
    refine ⟨20 * C_arith + 20, by omega, fun K _ H G_blk C_cand B_leaf B_blk B_glob L_c hLB hBG hOv1 hOv2 => ?_⟩
    exact Step2Gadgets.twoLevelFirstGoodFun_bound C_arith hCa
      (hArith K).2.1 (hArith K).2.2.1 (hArith K).2.2.2
      H G_blk C_cand B_leaf B_blk B_glob L_c hLB hBG hOv1 hOv2
  · -- Part 4a: `prefixIncFun`
    refine ⟨10 * C_arith + 20, by omega, fun K _ N_t B_own => ?_⟩
    exact Step2Gadgets.prefixIncFun_bound C_arith hCa (hArith K).2.1 N_t B_own
  · -- Part 4b: `runExpandFun`
    intro c hc
    obtain ⟨C_mp, hCmp, hMC⟩ := hMatchAll c hc
    refine ⟨3 * C_mp + 400 * (c : ℝ) * (C_arith : ℝ) + 400 * (c : ℝ), by positivity, ?_⟩
    intro K _ ι R T_buf B_pos W_tag hTB h hBW
    have hCaR : (1 : ℝ) ≤ (C_arith : ℝ) := by exact_mod_cast hCa
    exact Step2Gadgets.runExpandFun_bound c hc C_mp (C_arith : ℝ) κ hCmp hCaR hκ0
      (fun N_A N_B lkey v hlv => hMC K ι N_A N_B lkey v hlv)
      (fun B => by exact_mod_cast (hArith K).1 B)
      (fun B => by exact_mod_cast (hArith K).2.1 B)
      R T_buf B_pos W_tag hTB hBW
