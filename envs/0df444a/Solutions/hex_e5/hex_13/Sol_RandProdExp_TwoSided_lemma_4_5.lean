-- Prove2me | solution 1 for RandProdExp.TwoSided.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T09:29:28.398202+00:00
-- url     : https://prove2.me/submissions/65c3bbde-52b5-4518-8470-770df883213d

import Mathlib
import Definitions.hex_f3.hex_97.Def_GoodQLTC_dualCode
import Definitions.hex_01.hex_2d.Def_RandProdExp_TwoSided_Grid
import Definitions.hex_2f.hex_20.Def_RandProdExp_TwoSided_Codes

open RandProdExp.TwoSided

namespace P2M_e5135cbd

open GoodQLTC

variable {K : Type} [Field K]

theorem mem_dualCode {Ω : Type} [Fintype Ω] (W : Submodule K (Ω → K)) (y : Ω → K) :
    y ∈ dualCode W ↔ ∀ x ∈ W, x ⬝ᵥ y = 0 := Iff.rfl

/-- The double dual of a code is the code itself. -/
theorem dualCode_dualCode {Ω : Type} [Fintype Ω] (W : Submodule K (Ω → K)) :
    dualCode (dualCode W) = W := by
  classical
  apply le_antisymm
  · intro z hz
    rw [mem_dualCode] at hz
    by_contra hzW
    obtain ⟨f, hfz, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hzW inferInstance
    set y : Ω → K := fun i => f (fun j => if i = j then 1 else 0) with hy
    have hf : ∀ x : Ω → K, f x = x ⬝ᵥ y := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      simp [dotProduct, hy, smul_eq_mul]
    have hyW : y ∈ dualCode W := by
      rw [mem_dualCode]
      intro x hx
      rw [← hf]
      have : f x ∈ W.map f := Submodule.mem_map_of_mem hx
      rw [hfW] at this
      exact (Submodule.mem_bot K).mp this
    apply hfz
    rw [hf, dotProduct_comm]
    exact hz y hyW
  · intro w hw
    rw [mem_dualCode]
    intro y hy
    rw [mem_dualCode] at hy
    rw [dotProduct_comm]
    exact hy w hw

variable {D n : ℕ}

open Classical in
/-- The word equal to `b` along the `i`-line through `x` and zero elsewhere. -/
noncomputable def lineWord (i : Fin D) (x : Fin D → Fin n) (b : Fin n → K) :
    (Fin D → Fin n) → K :=
  fun y => if y ∈ axisLine i x then b (y i) else 0

theorem update_mem_axisLine (i : Fin D) (x : Fin D → Fin n) (t : Fin n) :
    Function.update x i t ∈ axisLine i x := by
  intro k hk
  exact Function.update_of_ne hk t x

theorem eq_update_of_mem_axisLine {i : Fin D} {x y : Fin D → Fin n} (hy : y ∈ axisLine i x) :
    y = Function.update x i (y i) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · rw [Function.update_of_ne hk]; exact hy k hk

theorem restrictLine_lineWord (i : Fin D) (x : Fin D → Fin n) (b : Fin n → K) :
    restrictLine (lineWord i x b) i x = b := by
  funext t
  simp [restrictLine, lineWord, update_mem_axisLine]

theorem lineWord_mem_lineCode (E : Submodule K (Fin n → K)) (i : Fin D) (x : Fin D → Fin n)
    {b : Fin n → K} (hb : b ∈ E) : lineWord i x b ∈ lineCode E i x := by
  refine ⟨fun y hy => ?_, ?_⟩
  · simp [lineWord, hy]
  · rw [restrictLine_lineWord]; exact hb

/-- The dot product with a word supported on a line only sees that line. -/
theorem dotProduct_of_supported_line (i : Fin D) (x : Fin D → Fin n)
    (c w : (Fin D → Fin n) → K) (hc : ∀ y, y ∉ axisLine i x → c y = 0) :
    c ⬝ᵥ w = restrictLine c i x ⬝ᵥ restrictLine w i x := by
  unfold dotProduct restrictLine
  symm
  apply Fintype.sum_of_injective (fun t => Function.update x i t) (Function.update_injective x i)
  · intro y hy
    have : y ∉ axisLine i x := by
      intro hmem
      exact hy ⟨y i, (eq_update_of_mem_axisLine hmem).symm⟩
    rw [hc y this, zero_mul]
  · intro t; rfl

/-- Decomposition of the dot product along the `i`-parallel lines. -/
theorem dotProduct_eq_sum_lines (i : Fin D) (a : Fin n) (v w : (Fin D → Fin n) → K) :
    v ⬝ᵥ w = ∑ y : {y : Fin D → Fin n // y i = a},
      restrictLine v i y.1 ⬝ᵥ restrictLine w i y.1 := by
  let e : {y : Fin D → Fin n // y i = a} × Fin n ≃ (Fin D → Fin n) :=
    { toFun := fun p => Function.update p.1.1 i p.2
      invFun := fun y => (⟨Function.update y i a, by simp⟩, y i)
      left_inv := by
        rintro ⟨⟨y, hy⟩, t⟩
        simp only [Function.update_self, Function.update_idem, Prod.mk.injEq, Subtype.mk.injEq,
          and_true]
        rw [← hy]; exact Function.update_eq_self i y
      right_inv := by
        intro y
        simp }
  unfold dotProduct
  rw [← e.sum_comp, Fintype.sum_prod_type]
  rfl

theorem axisCode_orth (E : Submodule K (Fin n → K)) (i : Fin D) (a : Fin n)
    {v w : (Fin D → Fin n) → K}
    (hv : v ∈ axisCode E i) (hw : w ∈ axisCode (dualCode E) i) : v ⬝ᵥ w = 0 := by
  rw [dotProduct_eq_sum_lines i a]
  apply Finset.sum_eq_zero
  intro y _
  exact (mem_dualCode _ _).mp (hw y.1) _ (hv y.1)

/-- Words orthogonal to a fixed word. -/
def orthOf {Ω : Type} [Fintype Ω] (z : Ω → K) : Submodule K (Ω → K) where
  carrier := {l | l ⬝ᵥ z = 0}
  add_mem' := by
    intro a b ha hb
    change a ⬝ᵥ z = 0 at ha
    change b ⬝ᵥ z = 0 at hb
    change (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro c a ha
    change a ⬝ᵥ z = 0 at ha
    change (c • a) ⬝ᵥ z = 0
    rw [smul_dotProduct, ha, smul_zero]

theorem main (hn : 2 ≤ n) (C : Fin D → Submodule K (Fin n → K)) (M : Set (Fin D → Fin n)) :
    List.TFAE [Extendable M C, InnerGenerated M (fun i => GoodQLTC.dualCode (C i)),
      Function.Surjective (restrictionMap M C), Function.Injective (tauMap M C)] := by
  classical
  set B : Fin D → Submodule K (Fin n → K) := fun i => dualCode (C i) with hB
  have a : Fin n := ⟨0, by omega⟩
  -- the check product is orthogonal to the tensor code
  have F2 : ∀ q ∈ checkProduct B, ∀ t ∈ tensorCode C, q ⬝ᵥ t = 0 := by
    intro q hq t ht
    have : checkProduct B ≤ orthOf t := by
      unfold checkProduct
      refine iSup_le fun i => ?_
      intro v hv
      show v ⬝ᵥ t = 0
      rw [dotProduct_comm]
      exact axisCode_orth (C i) i a ((Submodule.mem_iInf _).mp ht i) hv
    exact this hq
  -- the dual of the check product is contained in the tensor code
  have F1a : dualCode (checkProduct B) ≤ tensorCode C := by
    intro z hz
    rw [mem_dualCode] at hz
    unfold tensorCode
    rw [Submodule.mem_iInf]
    intro i x
    rw [← dualCode_dualCode (C i), mem_dualCode]
    intro b hb
    have hlw : lineWord i x b ∈ checkProduct B :=
      (le_iSup (fun i => axisCode (B i) i) i)
        (lineCode_le_axisCode (B i) i x (lineWord_mem_lineCode (B i) i x hb))
    have := hz _ hlw
    rwa [dotProduct_of_supported_line i x _ _ (lineWord_mem_lineCode (B i) i x hb).1,
      restrictLine_lineWord] at this
  have F1 : ∀ w, (∀ t ∈ tensorCode C, t ⬝ᵥ w = 0) → w ∈ checkProduct B := by
    intro w hw
    rw [← dualCode_dualCode (checkProduct B), mem_dualCode]
    intro z hz
    exact hw z (F1a hz)
  -- local words are the supported words orthogonal to the line sum
  have F3 : ∀ z, (∀ y, y ∉ M → z y = 0) → (∀ l ∈ lineSum M B, l ⬝ᵥ z = 0) →
      z ∈ localWords M C := by
    intro z hzM hz
    refine ⟨hzM, fun i x hsub => ?_⟩
    rw [← dualCode_dualCode (C i), mem_dualCode]
    intro b hb
    have hl : lineWord i x b ∈ lineSum M B := by
      unfold lineSum
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem x
        (Submodule.mem_iSup_of_mem hsub (lineWord_mem_lineCode (B i) i x hb)))
    have := hz _ hl
    rwa [dotProduct_of_supported_line i x _ _ (lineWord_mem_lineCode (B i) i x hb).1,
      restrictLine_lineWord] at this
  have F3' : ∀ z ∈ localWords M C, ∀ l ∈ lineSum M B, l ⬝ᵥ z = 0 := by
    intro z hz l hl
    have : lineSum M B ≤ orthOf z := by
      unfold lineSum
      refine iSup_le fun i => iSup_le fun x => iSup_le fun hsub => ?_
      intro v hv
      show v ⬝ᵥ z = 0
      rw [dotProduct_of_supported_line i x v z hv.1, dotProduct_comm]
      exact (mem_dualCode _ _).mp hv.2 _ (hz.2 i x hsub)
    exact this hl
  have LS : ∀ l ∈ lineSum M B, ∀ y, y ∉ M → l y = 0 := by
    intro l hl
    have : lineSum M B ≤ supported M := by
      unfold lineSum
      refine iSup_le fun i => iSup_le fun x => iSup_le fun hsub => ?_
      intro v hv y hy
      exact hv.1 y (fun h => hy (hsub h))
    exact this hl
  have F4 : ∀ z w : (Fin D → Fin n) → K, (∀ y, y ∉ M → z y = 0) →
      z ⬝ᵥ w = z ⬝ᵥ M.indicator w := by
    intro z w hz
    unfold dotProduct
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ M
    · rw [Set.indicator_of_mem hy]
    · rw [hz y hy, zero_mul, zero_mul]
  let P : ((Fin D → Fin n) → K) →ₗ[K] ((Fin D → Fin n) → K) :=
    { toFun := M.indicator
      map_add' := by
        intro u v; funext y; by_cases hy : y ∈ M <;> simp [Set.indicator, hy]
      map_smul' := by
        intro c u; funext y; by_cases hy : y ∈ M <;> simp [Set.indicator, hy] }
  have h21 : InnerGenerated M B → Extendable M C := by
    intro hIG f hf
    have hfU : f ∈ (tensorCode C).map P := by
      rw [← dualCode_dualCode ((tensorCode C).map P), mem_dualCode]
      intro w hw
      rw [mem_dualCode] at hw
      have hw' : M.indicator w ∈ checkProduct B := by
        apply F1
        intro t ht
        have h1 : t ⬝ᵥ M.indicator w = M.indicator t ⬝ᵥ w := by
          unfold dotProduct
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ M <;> simp [Set.indicator, hy]
        rw [h1]
        exact hw _ (Submodule.mem_map_of_mem ht)
      have hwM : ∀ y, y ∉ M → M.indicator w y = 0 := fun y hy => Set.indicator_of_notMem hy w
      have hwL := hIG _ hw' hwM
      have := F3' f hf _ hwL
      rw [dotProduct_comm, F4 f w hf.1, dotProduct_comm]
      exact this
    obtain ⟨t, ht, htf⟩ := hfU
    refine ⟨t, ht, fun y hy => ?_⟩
    have := congrFun htf y
    simp only [P, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hy] at this
    exact this
  have h12 : Extendable M C → InnerGenerated M B := by
    intro hExt c hcQ hcM
    rw [← dualCode_dualCode (lineSum M B), mem_dualCode]
    intro w hw
    rw [mem_dualCode] at hw
    have hw'loc : M.indicator w ∈ localWords M C := by
      apply F3
      · intro y hy; exact Set.indicator_of_notMem hy w
      · intro l hl
        rw [← F4 l w (LS l hl)]
        exact hw l hl
    obtain ⟨t, ht, htw⟩ := hExt _ hw'loc
    rw [dotProduct_comm, F4 c w hcM]
    have : c ⬝ᵥ M.indicator w = c ⬝ᵥ t := by
      unfold dotProduct
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : y ∈ M
      · rw [htw y hy]
      · rw [hcM y hy, zero_mul, zero_mul]
    rw [this]
    exact F2 c hcQ t ht
  have h13 : Extendable M C ↔ Function.Surjective (restrictionMap M C) := by
    constructor
    · intro hExt f
      obtain ⟨c, hc, hcf⟩ := hExt f.1 f.2
      refine ⟨⟨c, hc⟩, ?_⟩
      apply Subtype.ext
      funext y
      show M.indicator c y = f.1 y
      by_cases hy : y ∈ M
      · rw [Set.indicator_of_mem hy]; exact hcf y hy
      · rw [Set.indicator_of_notMem hy]; exact (f.2.1 y hy).symm
    · intro hs f hf
      obtain ⟨c, hc⟩ := hs ⟨f, hf⟩
      refine ⟨c.1, c.2, fun y hy => ?_⟩
      have := congrArg (fun g => g.1 y) hc
      simp only at this
      rw [← this]
      show c.1 y = M.indicator c.1 y
      rw [Set.indicator_of_mem hy]
  have h24 : InnerGenerated M B ↔ Function.Injective (tauMap M C) := by
    constructor
    · intro hIG
      rw [injective_iff_map_eq_zero]
      intro x hx
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      unfold tauMap at hx
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
      exact hIG _ hx z.2
    · intro hinj c hcQ hcM
      have hz : (⟨c, hcM⟩ : supported (K := K) M) ∈
          (lineSum M B).comap (supported M).subtype := by
        rw [← Submodule.Quotient.mk_eq_zero]
        apply hinj
        rw [map_zero]
        unfold tauMap
        rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hcQ
      exact hz
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 4 := h24
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_finish

end P2M_e5135cbd

theorem solution {K : Type} [Field K] (D n : ℕ) (hD : 1 ≤ D) (hn : 2 ≤ n)
    (C : Fin D → Submodule K (Fin n → K)) (M : Set (Fin D → Fin n)) :
    List.TFAE [Extendable M C, InnerGenerated M (fun i => GoodQLTC.dualCode (C i)),
      Function.Surjective (restrictionMap M C), Function.Injective (tauMap M C)] :=
  P2M_e5135cbd.main hn C M
