-- Prove2me | solution 1 for STOC2027BoolCSP.Approximation.sec2_expansion_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:35:08.751388+00:00
-- url     : https://prove2.me/submissions/8add37c0-5540-4b13-8ac0-2d77d8b7377d

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_8a.hex_ae.Def_STOC2027BoolCSP_Approximation_Pipeline

open STOC2027BoolCSP.Approximation

namespace PipeSec2

theorem unique_bits : ∀ (m : ℕ) (b : ℕ → Bool), ∃ v < 2 ^ m, ∀ i < m, v.testBit i = b i
  | 0, _ => ⟨0, by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | m + 1, b => by
      obtain ⟨v, hv, hb⟩ := unique_bits m (fun i => b (i + 1))
      refine ⟨Nat.bit (b 0) v, ?_, fun i hi => ?_⟩
      · rw [Nat.bit_val, pow_succ]; cases b 0 <;> simp <;> omega
      · cases i with
        | zero => exact Nat.testBit_bit_zero _ _
        | succ i => rw [Nat.testBit_bit_succ]; exact hb i (by omega)

theorem bits_inj {m v v' : ℕ} (hv : v < 2 ^ m) (hv' : v' < 2 ^ m)
    (h : ∀ i < m, v.testBit i = v'.testBit i) : v = v' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < m
  · exact h i hi
  · have h2 : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- Summing over the `2^m` numbers whose first `m` bits are prescribed picks out exactly one. -/
theorem sum_bits (m : ℕ) (b : ℕ → Bool) (g : ℕ → ℝ) :
    ∃ v < 2 ^ m, (∀ i < m, v.testBit i = b i) ∧
      ∑ u ∈ Finset.range (2 ^ m), (if ∀ i < m, u.testBit i = b i then g u else 0) = g v := by
  classical
  obtain ⟨v, hv, hb⟩ := unique_bits m b
  refine ⟨v, hv, hb, ?_⟩
  rw [Finset.sum_eq_single v]
  · rw [if_pos hb]
  · intro u hu hne
    rw [if_neg]
    intro hu'
    exact hne (bits_inj (Finset.mem_range.1 hu) hv fun i hi => (hu' i hi).trans (hb i hi).symm)
  · intro h; exact absurd (Finset.mem_range.2 hv) h

theorem list_range_sum (N : ℕ) (h : ℕ → ℝ) :
    ((List.range N).map h).sum = ∑ i ∈ Finset.range N, h i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem flatMap_sum {α β : Type} (l : List α) (g : α → List β) (h : β → ℝ) :
    ((l.flatMap g).map h).sum = (l.map fun a => ((g a).map h).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem filterMap_sum {α β : Type} (l : List α) (f : α → Option β) (F : β → ℝ) :
    ((l.filterMap f).map F).sum = (l.map fun a => (f a).elim 0 F).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.filterMap_cons]
      cases h : f a <;> simp [ih, h]

end PipeSec2

namespace PipeSec2

variable {n' k : ℕ}

/-- The extension of an assignment of `Fin n'` to all natural numbers. -/
def ext0 (x : Fin n' → Bool) (m : ℕ) : Bool := if h : m < n' then x ⟨m, h⟩ else false

/-- The weighted satisfaction indicator of a conjunction. -/
noncomputable def cval (x : Fin n' → Bool) (p : Conj n' k × ℚ) : ℝ :=
  (p.2 : ℝ) * if decide (∀ j, x (p.1.vars j) = p.1.sign j) = true then 1 else 0

/-- The value of a raw conjunction (zero if it is not a valid conjunction). -/
noncomputable def rv (x : Fin n' → Bool) (r : RawClause) : ℝ :=
  (RawClause.toConj n' k r).elim 0 (cval x)

theorem rv_eq (x : Fin n' → Bool) (r : RawClause) (hlen : r.vars.length = k)
    (hnd : r.vars.Nodup) (hlt : ∀ y ∈ r.vars, y < n') :
    rv (k := k) x r = (r.w : ℝ) *
      if ∀ m < k, ext0 x (r.vars.getD m 0) = r.signs.getD m false then 1 else 0 := by
  unfold rv RawClause.toConj
  rw [dif_pos ⟨hlen, hnd, hlt⟩]
  simp only [Option.elim, cval]
  congr 1
  have hiff : (∀ j : Fin k, x ⟨r.vars.get (Fin.cast hlen.symm j), hlt _ (List.get_mem _ _)⟩ =
      r.signs.getD j false) ↔ ∀ m < k, ext0 x (r.vars.getD m 0) = r.signs.getD m false := by
    constructor
    · intro h m hm
      have := h ⟨m, hm⟩
      have hm' : m < r.vars.length := hlen ▸ hm
      rw [List.getD_eq_getElem _ _ hm', ext0, dif_pos (hlt _ (List.getElem_mem hm'))]
      exact this
    · intro h j
      have := h j.val j.isLt
      have hm' : j.val < r.vars.length := hlen ▸ j.isLt
      rw [List.getD_eq_getElem _ _ hm', ext0, dif_pos (hlt _ (List.getElem_mem hm'))] at this
      exact this
  by_cases h : ∀ m < k, ext0 x (r.vars.getD m 0) = r.signs.getD m false
  · rw [if_pos h, if_pos]; simpa using hiff.2 h
  · rw [if_neg h, if_neg]; simpa using fun h' => h (hiff.1 h')

end PipeSec2

namespace PipeSec2

theorem getD_range_map {β : Type} (N : ℕ) (g : ℕ → β) (d : β) (m : ℕ) (hm : m < N) :
    ((List.range N).map g).getD m d = g m := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]; simp

theorem filler_lt (n L k t v j : ℕ) (ht : t < L) (hv : v < 2 ^ k) (hj : j < k) :
    fillerVar n k t v j < n + L * 2 ^ k * k := by
  unfold fillerVar
  have h1 : (t * 2 ^ k + v + 1) ≤ L * 2 ^ k := by
    have : (t + 1) * 2 ^ k ≤ L * 2 ^ k := Nat.mul_le_mul_right _ ht
    nlinarith
  have h2 : (t * 2 ^ k + v) * k + j < (t * 2 ^ k + v + 1) * k := by nlinarith
  have h3 : (t * 2 ^ k + v + 1) * k ≤ L * 2 ^ k * k := Nat.mul_le_mul_right _ h1
  omega

theorem filler_inj (n k t v : ℕ) : Function.Injective (fillerVar n k t v) := by
  intro a b h; unfold fillerVar at h; omega

/-- The value of the raw conjunction `(v, f)` of a constraint with distinct variables `Um`. -/
theorem rv_raw (n L k t : ℕ) (ht : t < L) (Um : List ℕ) (r0 : ℕ) (h0 : Um.length = r0)
    (hU : Um.Nodup) (hUn : ∀ y ∈ Um, y < n)
    (hr : r0 ≤ k) (v f : ℕ) (hv : v < 2 ^ r0) (w : ℚ)
    (x : Fin (n + L * 2 ^ k * k) → Bool) :
    rv (k := k) x { vars := Um ++ (List.range (k - r0)).map (fillerVar n k t v)
                    signs := (List.range r0).map (Nat.testBit v) ++
                      (List.range (k - r0)).map (Nat.testBit f)
                    w := w } =
      if ∀ j < k - r0, f.testBit j = ext0 x (fillerVar n k t v j) then
        (w : ℝ) * (if ∀ i < r0, v.testBit i = ext0 x (Um.getD i 0) then 1 else 0)
      else 0 := by
  subst h0
  have hv' : v < 2 ^ k := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hr)
  rw [rv_eq]
  · simp only
    set r0 := Um.length
    have hiff : (∀ m < k, ext0 x ((Um ++ (List.range (k - r0)).map (fillerVar n k t v)).getD m 0) =
        ((List.range r0).map (Nat.testBit v) ++ (List.range (k - r0)).map (Nat.testBit f)).getD m
          false) ↔ (∀ j < k - r0, f.testBit j = ext0 x (fillerVar n k t v j)) ∧
          (∀ i < r0, v.testBit i = ext0 x (Um.getD i 0)) := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, fun i hi => ?_⟩
        · have := h (r0 + j) (by omega)
          rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp),
            List.length_map, List.length_range, show r0 + j - r0 = j by omega,
            getD_range_map _ _ _ _ hj, getD_range_map _ _ _ _ hj] at this
          exact this.symm
        · have := h i (by omega)
          rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by simpa using hi),
            getD_range_map _ _ _ _ hi] at this
          exact this.symm
      · rintro ⟨h1, h2⟩ m hm
        by_cases hmr : m < r0
        · rw [List.getD_append _ _ _ _ hmr, List.getD_append _ _ _ _ (by simpa using hmr),
            getD_range_map _ _ _ _ hmr]
          exact (h2 m hmr).symm
        · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp; omega),
            List.length_map, List.length_range, getD_range_map _ _ _ _ (by omega),
            getD_range_map _ _ _ _ (by omega)]
          exact (h1 (m - r0) (by omega)).symm
    by_cases h1 : ∀ j < k - r0, f.testBit j = ext0 x (fillerVar n k t v j)
    · by_cases h2 : ∀ i < r0, v.testBit i = ext0 x (Um.getD i 0)
      · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 (hiff.1 h).2), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1, mul_zero]
  · simp; omega
  · rw [List.nodup_append]
    refine ⟨hU, (List.nodup_range).map (filler_inj n k t v), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨j, -, rfl⟩ := hb
    have := hUn a ha
    unfold fillerVar at hab; omega
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · have := hUn y hy; omega
    · simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      exact filler_lt n L k t v j ht hv' (by omega)

end PipeSec2

namespace PipeSec2

theorem constraint_sum (n L k t : ℕ) (ht : t < L) (c : Constraint n)
    (hc : (Finset.univ.image c.scope).card ≤ k) (x : Fin (n + L * 2 ^ k * k) → Bool) :
    ((constraintRaw n k t c).map (rv (k := k) x)).sum =
      if c.pred (fun j => ext0 x (c.scope j).val) then (c.weight : ℝ) else 0 := by
  classical
  set U := c.distinctVars with hUdef
  set Um := U.map (fun y => y.val) with hUm
  have hUnd : U.Nodup := List.nodup_dedup _
  have hr : U.length ≤ k := by
    have : U.length = (Finset.univ.image c.scope).card := by
      rw [hUdef, Constraint.distinctVars, ← List.card_toFinset]
      congr 1; ext a; simp
    omega
  unfold constraintRaw
  simp only [← hUdef]
  rw [if_pos hr, flatMap_sum]
  rw [List.map_congr_left (l := List.range (2 ^ U.length)) (g := fun v =>
      if ∀ i < U.length, v.testBit i = ext0 x (Um.getD i 0) then
        (if c.accepts v = true then (c.weight : ℝ) else 0) else 0)]
  swap
  · intro v hv
    rw [List.mem_range] at hv
    by_cases ha : c.accepts v = true
    · simp only [ha, if_true, List.map_map]
      rw [list_range_sum]
      have hrv : ∀ f ∈ Finset.range (2 ^ (k - U.length)),
          (rv (k := k) x ∘ fun f => RawClause.mk (U.map (fun y => y.val) ++
              (List.range (k - U.length)).map (fun j => fillerVar n k t v j))
            ((List.range U.length).map (Nat.testBit v) ++
              (List.range (k - U.length)).map (Nat.testBit f)) c.weight) f =
          if ∀ j < k - U.length, f.testBit j = ext0 x (fillerVar n k t v j) then
            (c.weight : ℝ) * (if ∀ i < U.length, v.testBit i = ext0 x (Um.getD i 0) then 1 else 0)
          else 0 := by
        intro f _
        exact rv_raw n L k t ht Um U.length (by simp [hUm]) (hUnd.map Fin.val_injective)
          (by intro y hy; simp only [hUm, List.mem_map] at hy; obtain ⟨z, -, rfl⟩ := hy; exact z.isLt)
          hr v f hv c.weight x
      rw [Finset.sum_congr rfl hrv]
      obtain ⟨f0, -, -, hsum⟩ := sum_bits (k - U.length) (fun j => ext0 x (fillerVar n k t v j))
        (fun _ => (c.weight : ℝ) *
          (if ∀ i < U.length, v.testBit i = ext0 x (Um.getD i 0) then 1 else 0))
      rw [hsum]
      split_ifs <;> simp
    · simp [ha]
  rw [list_range_sum]
  obtain ⟨v0, hv0, hb0, hsum⟩ := sum_bits U.length (fun i => ext0 x (Um.getD i 0))
    (fun v => if c.accepts v = true then (c.weight : ℝ) else 0)
  rw [hsum]
  have hacc : c.accepts v0 = c.pred (fun j => ext0 x (c.scope j).val) := by
    unfold Constraint.accepts
    congr 1
    funext j
    have hmem : c.scope j ∈ U := by
      rw [hUdef, Constraint.distinctVars, List.mem_dedup, List.mem_ofFn]; exact ⟨j, rfl⟩
    have hlt := List.idxOf_lt_length_of_mem hmem
    rw [← hUdef, hb0 _ hlt, hUm, List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp [List.getElem_idxOf hlt]
  rw [hacc]

end PipeSec2

namespace PipeSec2

theorem rawAux_sum (n L k : ℕ) (x : Fin (n + L * 2 ^ k * k) → Bool) :
    ∀ (cs : List (Constraint n)) (t : ℕ), t + cs.length ≤ L →
      (∀ c ∈ cs, (Finset.univ.image c.scope).card ≤ k) →
      ((rawAux n k t cs).map (rv (k := k) x)).sum =
        (cs.map fun c => if c.pred (fun j => ext0 x (c.scope j).val) then (c.weight : ℝ) else 0).sum
  | [], _, _, _ => by simp [rawAux]
  | c :: cs, t, hL, hc => by
      simp only [List.length_cons] at hL
      rw [rawAux, List.map_append, List.sum_append,
        constraint_sum n L k t (by omega) c (hc c (List.mem_cons_self ..)) x,
        rawAux_sum n L k x cs (t + 1) (by omega) (fun c' h => hc c' (List.mem_cons_of_mem _ h))]
      simp

theorem rawAux_weight (n k : ℕ) : ∀ (cs : List (Constraint n)) (t : ℕ) (r : RawClause),
    r ∈ rawAux n k t cs → ∃ c ∈ cs, r.w = c.weight
  | [], _, r, h => by simp [rawAux] at h
  | c :: cs, t, r, h => by
      rw [rawAux, List.mem_append] at h
      rcases h with h | h
      · refine ⟨c, List.mem_cons_self .., ?_⟩
        unfold constraintRaw at h
        dsimp only at h
        split_ifs at h with h1
        · simp only [List.mem_flatMap, List.mem_range] at h
          obtain ⟨v, -, hv⟩ := h
          split_ifs at hv with h2
          · simp only [List.mem_map, List.mem_range] at hv
            obtain ⟨f, -, rfl⟩ := hv
            rfl
          · simp at hv
        · simp at h
      · obtain ⟨c', hc', hw⟩ := rawAux_weight n k cs (t + 1) r h
        exact ⟨c', List.mem_cons_of_mem _ hc', hw⟩

end PipeSec2

open PipeSec2 in
theorem solution (k : ℕ) (I : Instance) (hI : I.IsMaxkCSP k) :
    (∀ c, 0 ≤ (expandInst k I).w c) ∧
    ∀ x : Fin (expandInst k I).n → Bool,
      (expandInst k I).val x = I.val (fun i => x (Fin.castLE (le_expandInst_n k I) i)) := by
  classical
  constructor
  · intro c
    show 0 ≤ ((expandList k I).get c).2
    have hmem : (expandList k I).get c ∈ (rawAux I.n k 0 I.cons).filterMap
        (RawClause.toConj (expandedN k I) k) := List.get_mem _ _
    rw [List.mem_filterMap] at hmem
    obtain ⟨r, hr, hrp⟩ := hmem
    obtain ⟨c', hc', hw⟩ := rawAux_weight I.n k I.cons 0 r hr
    unfold RawClause.toConj at hrp
    split_ifs at hrp
    · have h2 := congrArg Prod.snd (Option.some.inj hrp)
      simp only at h2
      exact (hw ▸ (hI c' hc').2 : 0 ≤ r.w).trans_eq h2
  · intro x
    have h1 : (expandInst k I).val x = ((expandList k I).map (cval (k := k) x)).sum := by
      unfold ConjInstance.val
      exact Fin.sum_univ_fun_getElem (expandList k I) (cval (k := k) x)
    let x' : Fin (I.n + I.cons.length * 2 ^ k * k) → Bool := x
    have h2 := rawAux_sum I.n I.cons.length k x' I.cons 0 (by simp)
      (fun c hc => (hI c hc).1)
    have h4 : ((expandList k I).map (cval (k := k) x)).sum =
        ((rawAux I.n k 0 I.cons).map (rv (k := k) x')).sum :=
      filterMap_sum (rawAux I.n k 0 I.cons) (RawClause.toConj (expandedN k I) k) (cval (k := k) x')
    rw [h1, h4, h2]
    unfold Instance.val
    congr 1
    refine List.map_congr_left fun c _ => ?_
    have : (fun j => ext0 x' (c.scope j).val) = fun j => x (Fin.castLE (le_expandInst_n k I) (c.scope j)) := by
      funext j
      have hlt : (c.scope j).val < I.n + I.cons.length * 2 ^ k * k :=
        lt_of_lt_of_le (c.scope j).isLt (le_expandInst_n k I)
      simp only [ext0]
      rw [dif_pos hlt]
      rfl
    simp only
    rw [this]
