-- Prove2me | solution 1 for AgainstProb.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:44:48.877049+00:00
-- url     : https://prove2.me/submissions/3f575793-7a1c-43b7-bc5f-c14933c9a900

import Mathlib
import Definitions.hex_5b.hex_53.Def_AgainstProb_GPT
import Theorems.hex_d7.hex_e3.Thm_AgainstProb_proposition_C_12
import Theorems.hex_f1.hex_43.Thm_AgainstProb_lemma_C_13
import Theorems.hex_01.hex_77.Thm_AgainstProb_lemma_C_11

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open QAlgorithms.Papers.Independent.Next46.P02 Filter Topology
open scoped ENNReal InnerProductSpace TensorProduct

open AgainstProb
open MeasureTheory

namespace T9Aux

/-- All bit strings of length `n`. -/
def strs : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (strs n).map ⟨List.cons false, List.cons_injective⟩ ∪
      (strs n).map ⟨List.cons true, List.cons_injective⟩

lemma mem_strs : ∀ n (s : List Bool), s ∈ strs n ↔ s.length = n := by
  intro n
  induction n with
  | zero => intro s; simp [strs, List.length_eq_zero_iff]
  | succ n ih =>
    intro s
    simp only [strs, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [(ih t).1 ht]
    · intro hs
      match s, hs with
      | b :: t, hs =>
        have ht : t.length = n := by simpa using hs
        cases b
        · left; exact ⟨t, (ih t).2 ht, rfl⟩
        · right; exact ⟨t, (ih t).2 ht, rfl⟩

lemma strs_disj (n : ℕ) : Disjoint ((strs n).map ⟨List.cons false, List.cons_injective⟩)
    ((strs n).map ⟨List.cons true, List.cons_injective⟩) := by
  rw [Finset.disjoint_left]
  intro s h1 h2
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h1 h2
  obtain ⟨t, _, rfl⟩ := h1
  obtain ⟨t', _, h⟩ := h2
  simp at h

lemma integral_split (f : ℝ → ℝ) (hf : Integrable f unitMeasure) (a b c : ℝ) (hab : a ≤ b)
    (hbc : b ≤ c) :
    ∫ x in Set.Icc a c, f x ∂unitMeasure =
      ∫ x in Set.Icc a b, f x ∂unitMeasure + ∫ x in Set.Icc b c, f x ∂unitMeasure := by
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
  apply integral_union_ae
  · rw [AEDisjoint]
    have hsub : Set.Icc a b ∩ Set.Icc b c ⊆ {b} := by
      intro x hx; simp only [Set.mem_inter_iff, Set.mem_Icc] at hx
      simp only [Set.mem_singleton_iff]; linarith [hx.1.2, hx.2.1]
    refine measure_mono_null hsub ?_
    rw [Measure.restrict_apply' measurableSet_Icc]
    exact measure_mono_null Set.inter_subset_left (Real.volume_singleton)
  · exact measurableSet_Icc.nullMeasurableSet
  · exact hf.integrableOn
  · exact hf.integrableOn

lemma dyadic_split (f : ℝ → ℝ) (hf : Integrable f unitMeasure) : ∀ (n : ℕ) (a ℓ : ℝ), 0 ≤ ℓ →
    ∫ x in Set.Icc a (a + ℓ), f x ∂unitMeasure =
      ∑ s ∈ strs n, ∫ x in Set.Icc (a + ℓ * dyLeft s) (a + ℓ * dyLeft s + ℓ * (1 / 2 : ℝ) ^ n),
        f x ∂unitMeasure := by
  intro n
  induction n with
  | zero => intro a ℓ _; simp [strs, dyLeft]
  | succ n ih =>
    intro a ℓ hℓ
    rw [integral_split f hf a (a + ℓ / 2) (a + ℓ) (by linarith) (by linarith)]
    rw [show a + ℓ = (a + ℓ / 2) + ℓ / 2 by ring]
    rw [show a + ℓ / 2 = a + ℓ / 2 from rfl]
    rw [ih a (ℓ / 2) (by linarith), ih (a + ℓ / 2) (ℓ / 2) (by linarith)]
    rw [strs, Finset.sum_union (strs_disj n), Finset.sum_map, Finset.sum_map]
    congr 1
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [Function.Embedding.coeFn_mk, dyLeft, Bool.false_eq_true, ↓reduceIte]
      congr 2 <;> ring
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      simp only [Function.Embedding.coeFn_mk, dyLeft, ↓reduceIte]
      congr 2 <;> ring

lemma keyUnit_eq_sum (n : ℕ) : keyUnit = ∑ s ∈ strs n, keyEff s := by
  apply LinearMap.ext
  intro f
  rw [LinearMap.sum_apply]
  have h := dyadic_split (f : ℝ → ℝ) (L1.integrable_coeFn f) n 0 1 zero_le_one
  simp only [zero_add, one_mul] at h
  show ∫ x in Set.Icc 0 1, (f : ℝ → ℝ) x ∂unitMeasure = _
  rw [h]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  have hl := (mem_strs n s).1 hs
  show _ = ∫ x in dyI s, (f : ℝ → ℝ) x ∂unitMeasure
  rw [dyI, hl]

/-- The affine involution `e ↦ u − e`. -/
def complAff {V : Type} [AddCommGroup V] [Module ℝ V] (u : V) : V →ᵃ[ℝ] V where
  toFun e := u - e
  linear := -LinearMap.id
  map_vadd' p v := by simp only [vadd_eq_add, LinearMap.neg_apply, LinearMap.id_coe, id_eq]; abel

lemma compl_mem_convexHull {V : Type} [AddCommGroup V] [Module ℝ V] (u : V) (G : Set V)
    (hG : ∀ g ∈ G, u - g ∈ G) (e : V) (he : e ∈ convexHull ℝ G) : u - e ∈ convexHull ℝ G := by
  have h1 : complAff u e ∈ (complAff u) '' convexHull ℝ G := Set.mem_image_of_mem _ he
  rw [AffineMap.image_convexHull] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨g, hg, rfl⟩
  exact hG g hg

lemma keyE_compl (e : Module.Dual ℝ L1I) (he : e ∈ keySystem.E) : keyUnit - e ∈ keySystem.E := by
  apply compl_mem_convexHull keyUnit _ _ e he
  rintro g ⟨n, R, hR, rfl⟩
  refine ⟨n, strs n \ R, fun s hs => (mem_strs n s).1 (Finset.mem_sdiff.1 hs).1, ?_⟩
  have hsub : R ⊆ strs n := fun s hs => (mem_strs n s).2 (hR s hs)
  rw [keyUnit_eq_sum n, ← Finset.sum_sdiff hsub, add_sub_cancel_right]

lemma lockE_compl (e : Module.Dual ℝ (L1I × ℝ)) (he : e ∈ lockSystem.E) :
    lockUnit - e ∈ lockSystem.E := by
  apply compl_mem_convexHull lockUnit _ _ e he
  rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact Or.inr ⟨s, rfl⟩
  · left; exact ⟨s, by simp [lockClosed]⟩

section tensor
variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

lemma dualTensor_tmul (a : Module.Dual ℝ V) (b : Module.Dual ℝ W) (x : V) (y : W) :
    dualTensor a b (x ⊗ₜ y) = a x * b y := by
  simp [dualTensor]

lemma dualTensor_sum_sum {p q : ℕ} (fa : Fin p → Module.Dual ℝ V) (fb : Fin q → Module.Dual ℝ W) :
    ∑ i, ∑ j, dualTensor (fa i) (fb j) = dualTensor (∑ i, fa i) (∑ j, fb j) := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.sum_apply, dualTensor_tmul, Finset.sum_mul_sum]

end tensor

/-! ### Distances -/

lemma sum_le_dist (A : GPTData) (M : Set (GPTFam A.V)) (f : GPTFam A.V) (hf : f ∈ M) (ω₁ ω₂ : A.S) :
    ∑ j, ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1| ≤ 2 * A.dist M ω₁ ω₂ := by
  unfold GPTData.dist
  set X := ⨆ g ∈ M, ∑ i, ENNReal.ofReal |g.e i ω₁.1 - g.e i ω₂.1| with hX
  have h1 : ∑ j, ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1| ≤ X := by
    rw [hX]; exact le_iSup₂_of_le f hf le_rfl
  have h2 : (2 : ℝ≥0∞) * ((1 / 2 : ℝ≥0∞) * X) = X := by
    rw [← mul_assoc, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [h2]; exact h1

lemma dist_triangle (A : GPTData) (M : Set (GPTFam A.V)) (x y z : A.S) :
    A.dist M x z ≤ A.dist M x y + A.dist M y z := by
  unfold GPTData.dist
  rw [← mul_add]
  gcongr
  apply iSup₂_le
  intro f hf
  calc ∑ i, ENNReal.ofReal |f.e i x.1 - f.e i z.1|
      ≤ ∑ i, (ENNReal.ofReal |f.e i x.1 - f.e i y.1| + ENNReal.ofReal |f.e i y.1 - f.e i z.1|) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ = ∑ i, ENNReal.ofReal |f.e i x.1 - f.e i y.1| + ∑ i, ENNReal.ofReal |f.e i y.1 - f.e i z.1| :=
        Finset.sum_add_distrib
    _ ≤ (⨆ g ∈ M, ∑ i, ENNReal.ofReal |g.e i x.1 - g.e i y.1|) +
          ⨆ g ∈ M, ∑ i, ENNReal.ofReal |g.e i y.1 - g.e i z.1| :=
        add_le_add (le_iSup₂_of_le f hf le_rfl) (le_iSup₂_of_le f hf le_rfl)

lemma dist_self (A : GPTData) (M : Set (GPTFam A.V)) (x : A.S) : A.dist M x x = 0 := by
  unfold GPTData.dist
  simp

/-- Two distances with `d ≤ d' ≤ C d` generate the same topology. -/
lemma topOf_eq {X : Type} (d d' : X → X → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ⊤) (hC0 : C ≠ 0)
    (h1 : ∀ x y, d x y ≤ d' x y) (h2 : ∀ x y, d' x y ≤ C * d x y)
    (ht : ∀ x y z, d x z ≤ d x y + d y z) (ht' : ∀ x y z, d' x z ≤ d' x y + d' y z)
    (hs : ∀ x, d x x = 0) (hs' : ∀ x, d' x x = 0) : topOf d = topOf d' := by
  apply le_antisymm
  · -- every `d'`-ball is open for `topOf d`
    apply le_generateFrom
    rintro U ⟨x, r, hr, rfl⟩
    have : {y | d' x y < r} = ⋃ y ∈ {y | d' x y < r}, {z | d y z < (r - d' x y) / C} := by
      ext z; constructor
      · intro hz
        refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
        simp only [Set.mem_ofPred_eq, hs]
        exact ENNReal.div_pos (ne_of_gt (tsub_pos_of_lt hz)) hC
      · intro hz
        obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.1 hz
        simp only [Set.mem_ofPred_eq] at hy hyz ⊢
        have hlt : d' y z < r - d' x y := by
          calc d' y z ≤ C * d y z := h2 y z
            _ = d y z * C := mul_comm _ _
            _ < ((r - d' x y) / C) * C := ENNReal.mul_lt_mul_left hC0 hC hyz
            _ = r - d' x y := ENNReal.div_mul_cancel hC0 hC
        calc d' x z ≤ d' x y + d' y z := ht' x y z
          _ < d' x y + (r - d' x y) := ENNReal.add_lt_add_left (ne_top_of_lt hy) hlt
          _ = r := add_tsub_cancel_of_le hy.le
    rw [this]
    refine @isOpen_biUnion X X (topOf d) _ _ (fun y hy => ?_)
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨y, (r - d' x y) / C, ENNReal.div_pos (ne_of_gt (tsub_pos_of_lt hy)) hC, rfl⟩
  · apply le_generateFrom
    rintro U ⟨x, r, hr, rfl⟩
    have : {y | d x y < r} = ⋃ y ∈ {y | d x y < r}, {z | d' y z < r - d x y} := by
      ext z; constructor
      · intro hz
        refine Set.mem_iUnion₂.2 ⟨z, hz, ?_⟩
        simp only [Set.mem_ofPred_eq, hs']
        exact tsub_pos_of_lt hz
      · intro hz
        obtain ⟨y, hy, hyz⟩ := Set.mem_iUnion₂.1 hz
        simp only [Set.mem_ofPred_eq] at hy hyz ⊢
        calc d x z ≤ d x y + d y z := ht x y z
          _ ≤ d x y + d' y z := add_le_add le_rfl (h1 y z)
          _ < d x y + (r - d x y) := ENNReal.add_lt_add_left (ne_top_of_lt hy) hyz
          _ = r := add_tsub_cancel_of_le hy.le
    rw [this]
    refine @isOpen_biUnion X X (topOf d') _ _ (fun y hy => ?_)
    apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨y, r - d x y, tsub_pos_of_lt hy, rfl⟩

/-! ### The key-lock system -/

lemma keyUnit_mem : keyUnit ∈ keySystem.E :=
  subset_convexHull ℝ _ ⟨0, strs 0, fun s hs => (mem_strs 0 s).1 hs, keyUnit_eq_sum 0⟩

lemma lockOpen_mem : lockOpen [] ∈ lockSystem.E :=
  subset_convexHull ℝ _ (Or.inl ⟨[], rfl⟩)

lemma twoK_meas (e : Module.Dual ℝ keySystem.V) (he : e ∈ keySystem.E) :
    keySystem.twoOutcome e ∈ keySystem.meas := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact he
    · exact keyE_compl e he
  · show ∑ i : Fin 2, ![e, keySystem.unit - e] i = keySystem.unit
    rw [Fin.sum_univ_two]; simp

lemma twoL_meas (e : Module.Dual ℝ lockSystem.V) (he : e ∈ lockSystem.E) :
    lockSystem.twoOutcome e ∈ lockSystem.meas := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · exact he
    · exact lockE_compl e he
  · show ∑ i : Fin 2, ![e, lockSystem.unit - e] i = lockSystem.unit
    rw [Fin.sum_univ_two]; simp

lemma prod_mem (eK : Module.Dual ℝ keyLock.A.V) (heK : eK ∈ keyLock.A.E)
    (eL : Module.Dual ℝ keyLock.B.V) (heL : eL ∈ keyLock.B.E) :
    keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL) ∈ keyLock.localMeas :=
  ⟨_, twoK_meas eK heK, _, twoL_meas eL heL, rfl⟩

lemma prod_sum (eK : Module.Dual ℝ keyLock.A.V) (eL : Module.Dual ℝ keyLock.B.V) :
    ∑ k, (keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL)).e k =
      keyLock.AB.unit := by
  set g : Fin 2 × Fin 2 → Module.Dual ℝ keyLock.AB.V := fun p =>
    keyLock.peff ((keyLock.A.twoOutcome eK).e p.1) ((keyLock.B.twoOutcome eL).e p.2) with hg
  have hsK : ∑ i : Fin 2, ![eK, keyLock.A.unit - eK] i = keyLock.A.unit := by
    rw [Fin.sum_univ_two]; simp
  have hsL : ∑ i : Fin 2, ![eL, keyLock.B.unit - eL] i = keyLock.B.unit := by
    rw [Fin.sum_univ_two]; simp
  have h3 : (∑ i : Fin 2, ∑ j : Fin 2, g (i, j)) =
      dualTensor (∑ i : Fin 2, ![eK, keyLock.A.unit - eK] i)
        (∑ j : Fin 2, ![eL, keyLock.B.unit - eL] j) := dualTensor_sum_sum _ _
  rw [hsK, hsL] at h3
  calc ∑ k, (keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL)).e k
      = ∑ k : Fin (2 * 2), g (finProdFinEquiv.symm k) := rfl
    _ = ∑ p, g p := Equiv.sum_comp finProdFinEquiv.symm g
    _ = ∑ i, ∑ j, g (i, j) := Fintype.sum_prod_type g
    _ = keyLock.AB.unit := h3

lemma prod_entry (eK : Module.Dual ℝ keyLock.A.V) (eL : Module.Dual ℝ keyLock.B.V) :
    (keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL)).e
      (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = keyLock.peff eK eL := by
  simp only [GPTBipartite.prodFam, Equiv.symm_apply_apply]
  rfl

/-- The distance `d_{M⊗}` on the key-lock state space. -/
noncomputable abbrev D0 : keyLock.AB.S → keyLock.AB.S → ℝ≥0∞ := keyLock.AB.dist keyLock.localMeas

lemma prod_bound (eK : Module.Dual ℝ keyLock.A.V) (heK : eK ∈ keyLock.A.E)
    (eL : Module.Dual ℝ keyLock.B.V) (heL : eL ∈ keyLock.B.E) (ω₁ ω₂ : keyLock.AB.S) :
    ENNReal.ofReal |keyLock.peff eK eL ω₁.1 - keyLock.peff eK eL ω₂.1| ≤ 2 * D0 ω₁ ω₂ := by
  have h := sum_le_dist keyLock.AB keyLock.localMeas _ (prod_mem eK heK eL heL) ω₁ ω₂
  refine le_trans ?_ h
  set f := keyLock.prodFam (keyLock.A.twoOutcome eK) (keyLock.B.twoOutcome eL) with hf
  calc ENNReal.ofReal |keyLock.peff eK eL ω₁.1 - keyLock.peff eK eL ω₂.1|
      = ENNReal.ofReal |f.e (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) ω₁.1 -
          f.e (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) ω₂.1| := by
        have he : f.e (finProdFinEquiv ((0 : Fin 2), (0 : Fin 2))) = keyLock.peff eK eL :=
          prod_entry eK eL
        rw [he]
    _ ≤ ∑ j, ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1| :=
        Finset.single_le_sum (f := fun j => ENNReal.ofReal |f.e j ω₁.1 - f.e j ω₂.1|)
          (fun j _ => zero_le) (Finset.mem_univ _)

lemma unit_bound (ω₁ ω₂ : keyLock.AB.S) :
    ENNReal.ofReal |keyLock.AB.unit ω₁.1 - keyLock.AB.unit ω₂.1| ≤ 2 * D0 ω₁ ω₂ := by
  have h := sum_le_dist keyLock.AB keyLock.localMeas _
    (prod_mem keyUnit keyUnit_mem (lockOpen []) lockOpen_mem) ω₁ ω₂
  refine le_trans ?_ h
  set f := keyLock.prodFam (keyLock.A.twoOutcome keyUnit) (keyLock.B.twoOutcome (lockOpen [])) with hf
  have hs := prod_sum keyUnit (lockOpen [])
  rw [← hf] at hs
  have h1 : keyLock.AB.unit ω₁.1 - keyLock.AB.unit ω₂.1 = ∑ j, (f.e j ω₁.1 - f.e j ω₂.1) := by
    rw [← hs, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_sub_distrib]
  rw [h1, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)

lemma E_bound (E : Module.Dual ℝ (L1I ⊗[ℝ] (L1I × ℝ))) (hE : E ∈ keyLockSystem.E) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ω₁ ω₂ : keyLock.AB.S,
      ENNReal.ofReal |E ω₁.1 - E ω₂.1| ≤ K * D0 ω₁ ω₂ := by
  obtain ⟨_, n, p, eK, eL, hmem, hform⟩ := hE
  set P : ℝ≥0∞ := ∑ i, ENNReal.ofReal (p i) with hP
  have hPt : P ≠ ⊤ := by
    rw [hP]; exact ENNReal.sum_ne_top.2 (fun i _ => ENNReal.ofReal_ne_top)
  set S : Module.Dual ℝ (L1I ⊗[ℝ] (L1I × ℝ)) := ∑ i, p i • dualTensor (eK i) (eL i) with hSdef
  have hSω : ∀ ω : L1I ⊗[ℝ] (L1I × ℝ), S ω = ∑ i, p i * dualTensor (eK i) (eL i) ω := by
    intro ω; rw [hSdef, LinearMap.sum_apply]; rfl
  have hS : ∀ ω₁ ω₂ : keyLock.AB.S, ENNReal.ofReal |S ω₁.1 - S ω₂.1| ≤ P * (2 * D0 ω₁ ω₂) := by
    intro ω₁ ω₂
    rw [hSω ω₁.1, hSω ω₂.1, ← Finset.sum_sub_distrib]
    calc ENNReal.ofReal |∑ i, (p i * dualTensor (eK i) (eL i) ω₁.1 - p i * dualTensor (eK i) (eL i) ω₂.1)|
        ≤ ENNReal.ofReal (∑ i, p i * |dualTensor (eK i) (eL i) ω₁.1 - dualTensor (eK i) (eL i) ω₂.1|) := by
          apply ENNReal.ofReal_le_ofReal
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg (hmem i).1]
      _ = ∑ i, ENNReal.ofReal (p i) *
            ENNReal.ofReal |dualTensor (eK i) (eL i) ω₁.1 - dualTensor (eK i) (eL i) ω₂.1| := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hmem i).1 (abs_nonneg _))]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [ENNReal.ofReal_mul (hmem i).1]
      _ ≤ ∑ i, ENNReal.ofReal (p i) * (2 * D0 ω₁ ω₂) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          gcongr
          exact prod_bound (eK i) (hmem i).2.1 (eL i) (hmem i).2.2 ω₁ ω₂
      _ = P * (2 * D0 ω₁ ω₂) := by rw [hP, Finset.sum_mul]
  refine ⟨2 + 2 * P, ENNReal.add_ne_top.2 ⟨by norm_num, ENNReal.mul_ne_top (by norm_num) hPt⟩,
    fun ω₁ ω₂ => ?_⟩
  rcases hform with hE | hE
  · rw [hE]
    calc ENNReal.ofReal |S ω₁.1 - S ω₂.1| ≤ P * (2 * D0 ω₁ ω₂) := hS ω₁ ω₂
      _ ≤ (2 + 2 * P) * D0 ω₁ ω₂ := by
          rw [show P * (2 * D0 ω₁ ω₂) = 0 + (2 * P) * D0 ω₁ ω₂ by ring, add_mul]
          gcongr; exact zero_le
  · rw [hE]
    have hu : ENNReal.ofReal |dualTensor keyUnit lockUnit ω₁.1 - dualTensor keyUnit lockUnit ω₂.1| ≤
        2 * D0 ω₁ ω₂ := unit_bound ω₁ ω₂
    have key : ∀ a b : L1I ⊗[ℝ] (L1I × ℝ),
        |(dualTensor keyUnit lockUnit - S) a - (dualTensor keyUnit lockUnit - S) b| ≤
          |dualTensor keyUnit lockUnit a - dualTensor keyUnit lockUnit b| + |S a - S b| := by
      intro a b
      rw [LinearMap.sub_apply, LinearMap.sub_apply,
        show dualTensor keyUnit lockUnit a - S a - (dualTensor keyUnit lockUnit b - S b) =
          (dualTensor keyUnit lockUnit a - dualTensor keyUnit lockUnit b) - (S a - S b) by ring]
      exact abs_sub _ _
    calc ENNReal.ofReal |(dualTensor keyUnit lockUnit - S) ω₁.1 - (dualTensor keyUnit lockUnit - S) ω₂.1|
        ≤ ENNReal.ofReal |dualTensor keyUnit lockUnit ω₁.1 - dualTensor keyUnit lockUnit ω₂.1| +
            ENNReal.ofReal |S ω₁.1 - S ω₂.1| := by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (key ω₁.1 ω₂.1)
      _ ≤ 2 * D0 ω₁ ω₂ + P * (2 * D0 ω₁ ω₂) := add_le_add hu (hS ω₁ ω₂)
      _ = (2 + 2 * P) * D0 ω₁ ω₂ := by ring


/-! ### Dyadic intervals -/

lemma dyLeft_bounds : ∀ s : List Bool, 0 ≤ dyLeft s ∧ dyLeft s + (1 / 2 : ℝ) ^ s.length ≤ 1 := by
  intro s
  induction s with
  | nil => simp [dyLeft]
  | cons b s ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [dyLeft, List.length_cons, pow_succ]
    constructor
    · split_ifs <;> linarith
    · split_ifs <;> nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s.length]

lemma dyI_sub (s : List Bool) : dyI s ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain ⟨h1, h2⟩ := dyLeft_bounds s
  simp only [dyI, Set.mem_Icc] at hx ⊢
  constructor <;> linarith [hx.1, hx.2]

lemma meas_dyI (s : List Bool) : MeasurableSet (dyI s) := measurableSet_Icc

lemma mu_dyI (s : List Bool) : unitMeasure.real (dyI s) = (1 / 2 : ℝ) ^ s.length := by
  show (volume.restrict (Set.Icc (0 : ℝ) 1) (dyI s)).toReal = _
  rw [Measure.restrict_apply (meas_dyI s), Set.inter_eq_left.2 (dyI_sub s), dyI, Real.volume_Icc]
  rw [ENNReal.toReal_ofReal (by have := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) s.length; linarith)]
  ring

lemma mu_inter_le (s t : List Bool) : unitMeasure.real (dyI t ∩ dyI s) ≤ (1 / 2 : ℝ) ^ t.length := by
  rw [← mu_dyI t]
  exact measureReal_mono Set.inter_subset_left

lemma sum_mu_inter (s : List Bool) (n : ℕ) :
    ∑ t ∈ strs n, unitMeasure.real (dyI t ∩ dyI s) = (1 / 2 : ℝ) ^ s.length := by
  have hf : Integrable ((dyI s).indicator (fun _ => (1 : ℝ))) unitMeasure :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have h := dyadic_split _ hf n 0 1 zero_le_one
  simp only [zero_add, one_mul] at h
  have hI : ∀ A : Set ℝ, MeasurableSet A →
      ∫ x in A, (dyI s).indicator (fun _ => (1 : ℝ)) x ∂unitMeasure = unitMeasure.real (A ∩ dyI s) := by
    intro A hA
    rw [setIntegral_indicator (meas_dyI s), setIntegral_const, smul_eq_mul, mul_one]
  rw [hI _ measurableSet_Icc, Set.inter_eq_right.2 (dyI_sub s), mu_dyI] at h
  rw [h]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [hI _ measurableSet_Icc, ← (mem_strs n t).1 ht]
  rfl

/-! ### States and effects -/

/-- The key state `2^{|t|} χ_{I_t}`. -/
noncomputable def kSt (t : List Bool) : L1I := ((2 : ℝ) ^ t.length) • chiI t

/-- The lock state `(χ_{I_t}, 1)`. -/
noncomputable def lSt (t : List Bool) : L1I × ℝ := (chiI t, 1)

/-- The closed lock `(0, 1)`. -/
noncomputable def lSt0 : L1I × ℝ := (0, 1)

lemma intOver_chiI (A : Set ℝ) (hA : MeasurableSet A) (t : List Bool) :
    intOver A (chiI t) = unitMeasure.real (dyI t ∩ A) := by
  show ∫ x in A, (chiI t : ℝ → ℝ) x ∂unitMeasure = _
  have := setIntegral_indicatorConstLp (μ := unitMeasure) (p := 1) hA (meas_dyI t)
    (measure_ne_top _ _) (1 : ℝ)
  rw [smul_eq_mul, mul_one] at this
  exact this

lemma keyEff_kSt (s t : List Bool) :
    keyEff s (kSt t) = (2 : ℝ) ^ t.length * unitMeasure.real (dyI t ∩ dyI s) := by
  rw [kSt, map_smul, smul_eq_mul, keyEff, intOver_chiI _ (meas_dyI s)]

lemma keyUnit_kSt (t : List Bool) : keyUnit (kSt t) = 1 := by
  rw [kSt, map_smul, smul_eq_mul, keyUnit, intOver_chiI _ measurableSet_Icc,
    Set.inter_eq_left.2 (dyI_sub t), mu_dyI]
  rw [← mul_pow]; norm_num

lemma lockOpen_lSt (t s : List Bool) :
    lockOpen t (lSt s) = (2 : ℝ) ^ t.length * unitMeasure.real (dyI s ∩ dyI t) := by
  simp only [lockOpen, lSt, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    smul_eq_mul]
  rw [intOver_chiI _ (meas_dyI t)]

lemma lockOpen_lSt0 (t : List Bool) : lockOpen t lSt0 = 0 := by
  simp [lockOpen, lSt0]

/-! ### Convexity arguments -/

lemma convexHull_le_of_gen {V : Type} [AddCommGroup V] [Module ℝ V] (G : Set V) (P : V → Prop)
    (hconv : Convex ℝ {v | P v}) (hG : ∀ g ∈ G, P g) : ∀ v ∈ convexHull ℝ G, P v := by
  intro v hv
  exact (convexHull_min (fun g hg => hG g hg) hconv) hv

lemma keyE_nonneg (e : Module.Dual ℝ L1I) (he : e ∈ keySystem.E) (t : List Bool) :
    0 ≤ e (kSt t) := by
  refine convexHull_le_of_gen _ (fun e => 0 ≤ e (kSt t)) ?_ ?_ e he
  · intro a ha b hb x y hx hy hxy
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at ha hb ⊢
    positivity
  · rintro g ⟨n, R, hR, rfl⟩
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonneg (fun s _ => by rw [keyEff_kSt]; positivity)

lemma keyE_avg (e : Module.Dual ℝ L1I) (he : e ∈ keySystem.E) (n : ℕ) :
    e (kSt []) = ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * e (kSt t) := by
  refine convexHull_le_of_gen _ (fun e : Module.Dual ℝ L1I =>
    e (kSt []) = ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * e (kSt t)) ?_ ?_ e he
  · intro a ha b hb x y hx hy hxy
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at ha hb ⊢
    rw [ha, hb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  · rintro g ⟨m, R, hR, rfl⟩
    simp only [LinearMap.sum_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [keyEff_kSt]
    have h1 : dyI [] ∩ dyI s = dyI s := by
      apply Set.inter_eq_right.2
      have := dyI_sub s
      simpa [dyI, dyLeft] using this
    rw [h1, mu_dyI]
    have h2 : ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ t.length * unitMeasure.real (dyI t ∩ dyI s)) =
        ∑ t ∈ strs n, unitMeasure.real (dyI t ∩ dyI s) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [(mem_strs n t).1 ht, ← mul_assoc, ← mul_pow]
      norm_num
    rw [h2, sum_mu_inter]
    simp

lemma keyS_unit (k : L1I) (hk : k ∈ keySystem.S) : keyUnit k = 1 := by
  refine convexHull_le_of_gen _ (fun k => keyUnit k = 1) ?_ ?_ k hk
  · intro a ha b hb x y hx hy hxy
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
    rw [ha, hb]; linarith
  · rintro g ⟨s, rfl⟩
    exact keyUnit_kSt s

lemma keyEff_S_nonneg (t : List Bool) (k : L1I) (hk : k ∈ keySystem.S) : 0 ≤ keyEff t k := by
  refine convexHull_le_of_gen _ (fun k => 0 ≤ keyEff t k) ?_ ?_ k hk
  · intro a ha b hb x y hx hy hxy
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
    positivity
  · rintro g ⟨s, rfl⟩
    show 0 ≤ keyEff t (kSt s)
    rw [keyEff_kSt]; positivity

lemma lockOpen_S (t : List Bool) (l : L1I × ℝ) (hl : l ∈ lockSystem.S) :
    0 ≤ lockOpen t l ∧ lockOpen t l ≤ 1 := by
  obtain ⟨hl2, hl1⟩ := hl
  have key : ∀ f ∈ convexHull ℝ (Set.range chiI ∪ {0}),
      0 ≤ (2 : ℝ) ^ t.length * intOver (dyI t) f ∧ (2 : ℝ) ^ t.length * intOver (dyI t) f ≤ 1 := by
    refine convexHull_le_of_gen _ _ ?_ ?_
    · intro a ha b hb x y hx hy hxy
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at ha hb ⊢
      constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
    · rintro g (⟨s, rfl⟩ | hg)
      · rw [intOver_chiI _ (meas_dyI t)]
        constructor
        · positivity
        · calc (2 : ℝ) ^ t.length * unitMeasure.real (dyI s ∩ dyI t)
              ≤ (2 : ℝ) ^ t.length * (1 / 2 : ℝ) ^ t.length := by
                gcongr
                rw [← mu_dyI t]
                exact measureReal_mono Set.inter_subset_right
            _ = 1 := by rw [← mul_pow]; norm_num
      · rw [Set.mem_singleton_iff] at hg
        subst hg
        simp
  have h := key l.1 hl1
  have e : lockOpen t l = (2 : ℝ) ^ t.length * intOver (dyI t) l.1 := by
    simp [lockOpen]
  rw [e]; exact h

lemma lockE_neg (e : Module.Dual ℝ (L1I × ℝ)) (he : e ∈ lockSystem.E) (n : ℕ) :
    ∑ t ∈ strs n, max (-e (chiI t, 0)) 0 ≤ e lSt0 := by
  refine convexHull_le_of_gen _ (fun e : Module.Dual ℝ (L1I × ℝ) =>
    ∑ t ∈ strs n, max (-e (chiI t, 0)) 0 ≤ e lSt0) ?_ ?_ e he
  · intro a ha b hb x y hx hy hxy
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at ha hb ⊢
    calc ∑ t ∈ strs n, max (-(x * a (chiI t, 0) + y * b (chiI t, 0))) 0
        ≤ ∑ t ∈ strs n, (x * max (-a (chiI t, 0)) 0 + y * max (-b (chiI t, 0)) 0) := by
          refine Finset.sum_le_sum (fun t _ => ?_)
          apply max_le
          · nlinarith [le_max_left (-a (chiI t, 0)) 0, le_max_left (-b (chiI t, 0)) 0]
          · nlinarith [le_max_right (-a (chiI t, 0)) 0, le_max_right (-b (chiI t, 0)) 0]
      _ = x * ∑ t ∈ strs n, max (-a (chiI t, 0)) 0 + y * ∑ t ∈ strs n, max (-b (chiI t, 0)) 0 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ x * a lSt0 + y * b lSt0 := by gcongr
  · rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · have h0 : ∀ t, 0 ≤ lockOpen s (chiI t, 0) := by
        intro t
        simp only [lockOpen, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, smul_eq_mul]
        rw [intOver_chiI _ (meas_dyI s)]; positivity
      have : ∀ t, max (-lockOpen s (chiI t, 0)) 0 = 0 := fun t => by
        rw [max_eq_right]; linarith [h0 t]
      simp only [this, Finset.sum_const_zero, lockOpen_lSt0, le_refl]
    · have hval : ∀ t, lockClosed s (chiI t, 0) = -((2 : ℝ) ^ s.length * unitMeasure.real (dyI t ∩ dyI s)) := by
        intro t
        simp only [lockClosed, lockUnit, lockOpen, LinearMap.sub_apply, LinearMap.snd_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.fst_apply, smul_eq_mul]
        rw [intOver_chiI _ (meas_dyI s)]; ring
      have hmax : ∀ t, max (-lockClosed s (chiI t, 0)) 0 =
          (2 : ℝ) ^ s.length * unitMeasure.real (dyI t ∩ dyI s) := by
        intro t; rw [hval, neg_neg, max_eq_left (by positivity)]
      simp only [hmax]
      rw [← Finset.mul_sum, sum_mu_inter, ← mul_pow]
      have : lockClosed s lSt0 = 1 := by
        simp [lockClosed, lockUnit, lockOpen, lSt0]
      rw [this]; norm_num

/-! ### The two families of states -/

lemma card_strs : ∀ n, (strs n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [strs]
  | succ n ih =>
    rw [strs, Finset.card_union_of_disjoint (strs_disj n), Finset.card_map, Finset.card_map, ih]
    ring

lemma kSt_mem (t : List Bool) : kSt t ∈ keySystem.S :=
  subset_convexHull ℝ _ ⟨t, rfl⟩

lemma lSt_mem (t : List Bool) : lSt t ∈ lockSystem.S :=
  ⟨rfl, subset_convexHull ℝ _ (Or.inl ⟨t, rfl⟩)⟩

lemma lSt0_mem : lSt0 ∈ lockSystem.S :=
  ⟨rfl, subset_convexHull ℝ _ (Or.inr rfl)⟩

lemma om_mem : (kSt [] ⊗ₜ[ℝ] lSt0 : L1I ⊗[ℝ] (L1I × ℝ)) ∈ keyLockSystem.S :=
  subset_convexHull ℝ _ ⟨kSt [], kSt_mem [], lSt0, lSt0_mem, rfl⟩

/-- The product state `χ_{[0,1]} ⊗ (0, 1)`. -/
noncomputable def om : keyLock.AB.S := ⟨_, om_mem⟩

lemma omn_mem (n : ℕ) : (∑ t ∈ strs n, ((1 / 2 : ℝ) ^ n) • (kSt t ⊗ₜ[ℝ] lSt t) : L1I ⊗[ℝ] (L1I × ℝ)) ∈
    keyLockSystem.S := by
  apply (convex_convexHull ℝ _).sum_mem
  · intro t _; positivity
  · rw [Finset.sum_const, card_strs, nsmul_eq_mul]; push_cast; rw [← mul_pow]; norm_num
  · intro t _
    exact subset_convexHull ℝ _ ⟨kSt t, kSt_mem t, lSt t, lSt_mem t, rfl⟩

/-- The correlated key-lock state `2^{-n} Σ_t 2^n χ_{I_t} ⊗ (χ_{I_t}, 1)`. -/
noncomputable def omn (n : ℕ) : keyLock.AB.S := ⟨_, omn_mem n⟩

lemma dT_om (a : Module.Dual ℝ L1I) (b : Module.Dual ℝ (L1I × ℝ)) :
    dualTensor a b om.1 = a (kSt []) * b lSt0 := dualTensor_tmul a b _ _

lemma dT_omn (a : Module.Dual ℝ L1I) (b : Module.Dual ℝ (L1I × ℝ)) (n : ℕ) :
    dualTensor a b (omn n).1 = ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * (a (kSt t) * b (lSt t)) := by
  show dualTensor a b (∑ t ∈ strs n, ((1 / 2 : ℝ) ^ n) • (kSt t ⊗ₜ[ℝ] lSt t)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [map_smul, dualTensor_tmul, smul_eq_mul]

/-! ### `d_{M⊗}(ω, ω_n) ≤ 2^{-n}` -/

lemma pair_bound (a : Module.Dual ℝ L1I) (ha : a ∈ keySystem.E) (b : Module.Dual ℝ (L1I × ℝ)) (n : ℕ) :
    |dualTensor a b om.1 - dualTensor a b (omn n).1| ≤
      ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * (a (kSt t) * |b (chiI t, 0)|) := by
  rw [dT_om, dT_omn, keyE_avg a ha n, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun t _ => ?_))
  have hb : b lSt0 - b (lSt t) = -b (chiI t, 0) := by
    rw [← map_sub, ← map_neg]
    congr 1
    simp [lSt0, lSt]
  rw [show (1 / 2 : ℝ) ^ n * a (kSt t) * b lSt0 - (1 / 2 : ℝ) ^ n * (a (kSt t) * b (lSt t)) =
    (1 / 2 : ℝ) ^ n * a (kSt t) * (b lSt0 - b (lSt t)) by ring, hb, abs_mul, abs_neg,
    abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) ^ n), abs_of_nonneg (keyE_nonneg a ha t)]
  ring_nf; rfl

lemma d_bound (n : ℕ) : keyLock.AB.dist keyLock.localMeas om (omn n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  have hsum : ∀ f ∈ keyLock.localMeas,
      ∑ k, ENNReal.ofReal |f.e k om.1 - f.e k (omn n).1| ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
    rintro f ⟨fa, hfa, fb, hfb, rfl⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨a, ha⟩ : ∃ a : Fin fa.n → Module.Dual ℝ L1I, a = fa.e := ⟨fa.e, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin fb.n → Module.Dual ℝ (L1I × ℝ), b = fb.e := ⟨fb.e, rfl⟩
    have haE : ∀ i, a i ∈ keySystem.E := by rw [ha]; exact hfa.1
    have hbE : ∀ j, b j ∈ lockSystem.E := by rw [hb]; exact hfb.1
    have hasum : ∑ i, a i = keyUnit := by rw [ha]; exact hfa.2
    have hbsum : ∑ j, b j = lockUnit := by rw [hb]; exact hfb.2
    set g : Fin fa.n × Fin fb.n → ℝ := fun p =>
      |dualTensor (a p.1) (b p.2) om.1 - dualTensor (a p.1) (b p.2) (omn n).1| with hg
    have hre : ∑ k, |(keyLock.prodFam fa fb).e k om.1 - (keyLock.prodFam fa fb).e k (omn n).1| =
        ∑ i, ∑ j, g (i, j) := by
      have e1 : ∑ k, |(keyLock.prodFam fa fb).e k om.1 - (keyLock.prodFam fa fb).e k (omn n).1| =
          ∑ k, g (finProdFinEquiv.symm k) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hg, ha, hb]
        rfl
      rw [e1, Equiv.sum_comp finProdFinEquiv.symm g, Fintype.sum_prod_type]
    rw [hre]
    have hfa1 : ∀ t, ∑ i, a i (kSt t) = 1 := by
      intro t
      rw [← LinearMap.sum_apply, hasum]
      exact keyUnit_kSt t
    have hfb0 : ∀ t, ∑ j, b j (chiI t, 0) = 0 := by
      intro t
      rw [← LinearMap.sum_apply, hbsum]
      rfl
    have hfb1 : ∑ j, b j lSt0 = 1 := by
      rw [← LinearMap.sum_apply, hbsum]
      rfl
    calc ∑ i, ∑ j, g (i, j)
        ≤ ∑ i, ∑ j, ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * (a i (kSt t) * |b j (chiI t, 0)|) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
            pair_bound (a i) (haE i) (b j) n))
      _ = ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * ((∑ i, a i (kSt t)) * ∑ j, |b j (chiI t, 0)|) := by
          have e : ∀ t, (1 / 2 : ℝ) ^ n * ((∑ i, a i (kSt t)) * ∑ j, |b j (chiI t, 0)|) =
              ∑ i, ∑ j, (1 / 2 : ℝ) ^ n * (a i (kSt t) * |b j (chiI t, 0)|) := by
            intro t
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum]
          rw [Finset.sum_congr rfl (fun t _ => e t)]
          symm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.sum_comm]
      _ = ∑ t ∈ strs n, (1 / 2 : ℝ) ^ n * (2 * ∑ j, max (-b j (chiI t, 0)) 0) := by
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [hfa1 t, one_mul]
          congr 1
          have h : ∀ j, |b j (chiI t, 0)| = b j (chiI t, 0) + 2 * max (-b j (chiI t, 0)) 0 := by
            intro j
            rcases le_total 0 (b j (chiI t, 0)) with h | h
            · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
            · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
          simp only [h, Finset.sum_add_distrib, hfb0 t, zero_add, Finset.mul_sum]
      _ = 2 * (1 / 2 : ℝ) ^ n * ∑ j, ∑ t ∈ strs n, max (-b j (chiI t, 0)) 0 := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun t _ => by ring))
      _ ≤ 2 * (1 / 2 : ℝ) ^ n * ∑ j, b j lSt0 := by
          gcongr with j
          exact lockE_neg (b j) (hbE j) n
      _ = 2 * (1 / 2 : ℝ) ^ n := by rw [hfb1, mul_one]
  unfold GPTData.dist
  calc (1 / 2 : ℝ≥0∞) * ⨆ f ∈ keyLock.localMeas, ∑ i, ENNReal.ofReal |f.e i om.1 - f.e i (omn n).1|
      ≤ (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ n) := by
        gcongr
        exact iSup₂_le hsum
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
        rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
        rw [show ENNReal.ofReal 2 = 2 by simp, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
          one_mul]

/-! ### `δ(ω, ω_n) ≥ 1/2` -/

/-- The effect "the key opens the lock". -/
noncomputable def Eeff (n : ℕ) : Module.Dual ℝ (L1I ⊗[ℝ] (L1I × ℝ)) :=
  ∑ t ∈ strs n, dualTensor (keyEff t) (lockOpen t)

lemma Eeff_tmul (n : ℕ) (k : L1I) (l : L1I × ℝ) :
    Eeff n (k ⊗ₜ[ℝ] l) = ∑ t ∈ strs n, keyEff t k * lockOpen t l := by
  rw [Eeff, LinearMap.sum_apply]
  simp only [dualTensor_tmul]

lemma Eeff_prod (n : ℕ) (k : L1I) (hk : k ∈ keySystem.S) (l : L1I × ℝ) (hl : l ∈ lockSystem.S) :
    0 ≤ Eeff n (k ⊗ₜ[ℝ] l) ∧ Eeff n (k ⊗ₜ[ℝ] l) ≤ 1 := by
  rw [Eeff_tmul]
  have hsum : ∑ t ∈ strs n, keyEff t k = 1 := by
    rw [← LinearMap.sum_apply, ← keyUnit_eq_sum]; exact keyS_unit k hk
  constructor
  · exact Finset.sum_nonneg (fun t _ => mul_nonneg (keyEff_S_nonneg t k hk) (lockOpen_S t l hl).1)
  · calc ∑ t ∈ strs n, keyEff t k * lockOpen t l ≤ ∑ t ∈ strs n, keyEff t k * 1 :=
          Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (lockOpen_S t l hl).2
            (keyEff_S_nonneg t k hk))
      _ = 1 := by simp only [mul_one, hsum]

lemma unit_prod (k : L1I) (hk : k ∈ keySystem.S) (l : L1I × ℝ) (hl : l ∈ lockSystem.S) :
    dualTensor keyUnit lockUnit (k ⊗ₜ[ℝ] l) = 1 := by
  rw [dualTensor_tmul, keyS_unit k hk]
  obtain ⟨hl2, _⟩ := hl
  simp [lockUnit, hl2]

lemma Eeff_S (n : ℕ) : ∀ v ∈ convexHull ℝ {v : L1I ⊗[ℝ] (L1I × ℝ) |
      ∃ k : L1I, k ∈ keySystem.S ∧ ∃ l : L1I × ℝ, l ∈ lockSystem.S ∧ v = k ⊗ₜ[ℝ] l},
    Eeff n v ∈ Set.Icc (0 : ℝ) 1 ∧ (dualTensor keyUnit lockUnit - Eeff n) v ∈ Set.Icc (0 : ℝ) 1 := by
  refine convexHull_le_of_gen _ _ ?_ ?_
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, map_add, map_smul, smul_eq_mul, LinearMap.sub_apply] at hx hy ⊢
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro v ⟨k, hk, l, hl, rfl⟩
    have h1 := Eeff_prod n k hk l hl
    have h2 := unit_prod k hk l hl
    have h3 : (dualTensor keyUnit lockUnit - Eeff n) (k ⊗ₜ[ℝ] l) =
        dualTensor keyUnit lockUnit (k ⊗ₜ[ℝ] l) - Eeff n (k ⊗ₜ[ℝ] l) := LinearMap.sub_apply _ _ _
    rw [Set.mem_Icc, Set.mem_Icc, h3, h2]
    exact ⟨h1, by linarith [h1.2], by linarith [h1.1]⟩

lemma Eeff_form (n : ℕ) : ∃ (m : ℕ) (p : Fin m → ℝ) (eK : Fin m → Module.Dual ℝ L1I)
    (eL : Fin m → Module.Dual ℝ (L1I × ℝ)),
    (∀ i, 0 ≤ p i ∧ eK i ∈ keySystem.E ∧ eL i ∈ lockSystem.E) ∧
      Eeff n = ∑ i, p i • dualTensor (eK i) (eL i) := by
  set e := (strs n).equivFin with he
  refine ⟨(strs n).card, fun _ => 1, fun i => keyEff (e.symm i).1, fun i => lockOpen (e.symm i).1,
    fun i => ⟨zero_le_one, ?_, ?_⟩, ?_⟩
  · exact subset_convexHull ℝ _ ⟨(e.symm i).1.length, {(e.symm i).1}, by simp, by simp⟩
  · exact subset_convexHull ℝ _ (Or.inl ⟨_, rfl⟩)
  · simp only [one_smul]
    rw [Eeff, ← Finset.sum_coe_sort (strs n)]
    exact (Equiv.sum_comp e.symm (fun t => dualTensor (keyEff t.1) (lockOpen t.1))).symm

lemma Eeff_mem (n : ℕ) : Eeff n ∈ keyLockSystem.E := by
  obtain ⟨m, p, eK, eL, hmem, heq⟩ := Eeff_form n
  exact ⟨fun v hv => (Eeff_S n v hv).1, m, p, eK, eL, hmem, Or.inl heq⟩

lemma compl_mem (n : ℕ) : dualTensor keyUnit lockUnit - Eeff n ∈ keyLockSystem.E := by
  obtain ⟨m, p, eK, eL, hmem, heq⟩ := Eeff_form n
  exact ⟨fun v hv => (Eeff_S n v hv).2, m, p, eK, eL, hmem, Or.inr (by rw [heq])⟩

lemma Eeff_om (n : ℕ) : Eeff n om.1 = 0 := by
  show Eeff n (kSt [] ⊗ₜ[ℝ] lSt0) = 0
  rw [Eeff_tmul]
  simp [lockOpen_lSt0]

lemma Eeff_omn (n : ℕ) : 1 ≤ Eeff n (omn n).1 := by
  show 1 ≤ Eeff n (∑ t ∈ strs n, ((1 / 2 : ℝ) ^ n) • (kSt t ⊗ₜ[ℝ] lSt t))
  rw [map_sum]
  simp only [map_smul, Eeff_tmul, smul_eq_mul]
  have hdiag : ∀ s ∈ strs n, (1 : ℝ) ≤
      (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * ∑ t ∈ strs n, keyEff t (kSt s) * lockOpen t (lSt s)) := by
    intro s hs
    have hl := (mem_strs n s).1 hs
    have h1 : keyEff s (kSt s) * lockOpen s (lSt s) = 1 := by
      rw [keyEff_kSt, lockOpen_lSt, Set.inter_self, mu_dyI, ← mul_pow]
      norm_num
    have h2 : keyEff s (kSt s) * lockOpen s (lSt s) ≤ ∑ t ∈ strs n, keyEff t (kSt s) * lockOpen t (lSt s) :=
      Finset.single_le_sum (f := fun t => keyEff t (kSt s) * lockOpen t (lSt s))
        (fun t _ => mul_nonneg (keyEff_S_nonneg t _ (kSt_mem s)) (lockOpen_S t _ (lSt_mem s)).1) hs
    rw [← mul_assoc, ← mul_pow]
    norm_num
    linarith
  have hcard : ((strs n).card : ℝ) = (2 : ℝ) ^ n := by rw [card_strs]; push_cast; rfl
  calc (1 : ℝ) = ∑ s ∈ strs n, (1 / 2 : ℝ) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, ← mul_pow]; norm_num
    _ ≤ ∑ s ∈ strs n, (1 / 2 : ℝ) ^ n * ∑ t ∈ strs n, keyEff t (kSt s) * lockOpen t (lSt s) := by
        refine Finset.sum_le_sum (fun s hs => ?_)
        have := hdiag s hs
        have h2pos : (0 : ℝ) < 2 ^ n := by positivity
        have : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n *
            ∑ t ∈ strs n, keyEff t (kSt s) * lockOpen t (lSt s))) :=
          le_mul_of_one_le_right (by positivity) this
        calc (1 / 2 : ℝ) ^ n ≤ _ := this
          _ = (1 / 2 : ℝ) ^ n * ∑ t ∈ strs n, keyEff t (kSt s) * lockOpen t (lSt s) := by
              rw [← mul_assoc, ← mul_assoc, ← mul_pow]; norm_num

lemma twoOutcome_sum (A : GPTData) (E : Module.Dual ℝ A.V) :
    ∑ i, (A.twoOutcome E).e i = A.unit := by
  show ∑ i : Fin 2, ![E, A.unit - E] i = A.unit
  rw [Fin.sum_univ_two]; simp

lemma delta_bound (n : ℕ) : (1 / 2 : ℝ≥0∞) ≤ keyLock.AB.delta om (omn n) := by
  obtain ⟨E, hE⟩ : ∃ E : Module.Dual ℝ keyLock.AB.V, E = Eeff n := ⟨Eeff n, rfl⟩
  have hE0 : E om.1 = 0 := by rw [hE]; exact Eeff_om n
  have hE1 : 1 ≤ E (omn n).1 := by rw [hE]; exact Eeff_omn n
  have hEmem : E ∈ keyLock.AB.E := by rw [hE]; exact Eeff_mem n
  have hcmem : keyLock.AB.unit - E ∈ keyLock.AB.E := by rw [hE]; exact compl_mem n
  have hmeas : keyLock.AB.twoOutcome E ∈ keyLock.AB.meas := by
    refine ⟨fun i => ?_, twoOutcome_sum _ _⟩
    fin_cases i
    · exact hEmem
    · exact hcmem
  unfold GPTData.delta GPTData.dist
  have he0 : (keyLock.AB.twoOutcome E).e ⟨0, Nat.zero_lt_two⟩ = E := rfl
  have hterm : ENNReal.ofReal 1 ≤ ∑ i, ENNReal.ofReal
      |(keyLock.AB.twoOutcome E).e i om.1 - (keyLock.AB.twoOutcome E).e i (omn n).1| := by
    have h0 : ENNReal.ofReal 1 ≤ ENNReal.ofReal |(keyLock.AB.twoOutcome E).e ⟨0, Nat.zero_lt_two⟩ om.1 -
        (keyLock.AB.twoOutcome E).e ⟨0, Nat.zero_lt_two⟩ (omn n).1| := by
      apply ENNReal.ofReal_le_ofReal
      rw [he0, hE0, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      exact hE1
    exact le_trans h0 (Finset.single_le_sum (f := fun i => ENNReal.ofReal
      |(keyLock.AB.twoOutcome E).e i om.1 - (keyLock.AB.twoOutcome E).e i (omn n).1|)
      (fun i _ => zero_le) (Finset.mem_univ _))
  calc (1 / 2 : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) * ENNReal.ofReal 1 := by simp
    _ ≤ (1 / 2 : ℝ≥0∞) * ⨆ f ∈ keyLock.AB.meas, ∑ i, ENNReal.ofReal |f.e i om.1 - f.e i (omn n).1| := by
        gcongr
        exact le_trans hterm (le_iSup₂_of_le (keyLock.AB.twoOutcome E) hmeas le_rfl)

/-! ### Topology -/

lemma open_ball_inside {X : Type} (d : X → X → ℝ≥0∞) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (U : Set X) (hU : IsOpen[topOf d] U) : ∀ x ∈ U, ∃ r > 0, ∀ y, d x y < r → y ∈ U := by
  induction hU with
  | basic s hs =>
    obtain ⟨z, r, hr, rfl⟩ := hs
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    refine ⟨r - d z x, tsub_pos_of_lt hx, fun y hy => ?_⟩
    simp only [Set.mem_ofPred_eq]
    calc d z y ≤ d z x + d x y := ht z x y
      _ < d z x + (r - d z x) := ENNReal.add_lt_add_left (ne_top_of_lt hx) hy
      _ = r := add_tsub_cancel_of_le hx.le
  | univ => intro x _; exact ⟨1, one_pos, fun y _ => Set.mem_univ y⟩
  | inter s t _ _ ihs iht =>
    intro x hx
    obtain ⟨r1, hr1, h1⟩ := ihs x hx.1
    obtain ⟨r2, hr2, h2⟩ := iht x hx.2
    exact ⟨min r1 r2, lt_min hr1 hr2, fun y hy =>
      ⟨h1 y (lt_of_lt_of_le hy (min_le_left _ _)), h2 y (lt_of_lt_of_le hy (min_le_right _ _))⟩⟩
  | sUnion S _ ih =>
    intro x hx
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨r, hr, h⟩ := ih s hs x hxs
    exact ⟨r, hr, fun y hy => ⟨s, hs, h y hy⟩⟩


/-! ### Nested dyadic intervals -/

lemma dyLeft_append : ∀ s u : List Bool,
    dyLeft (s ++ u) = dyLeft s + (1 / 2 : ℝ) ^ s.length * dyLeft u := by
  intro s
  induction s with
  | nil => intro u; simp [dyLeft]
  | cons b s ih =>
    intro u
    simp only [List.cons_append, dyLeft, List.length_cons, pow_succ, ih u]
    ring

lemma dyI_append_sub (s u : List Bool) : dyI (s ++ u) ⊆ dyI s := by
  intro x hx
  obtain ⟨hu1, hu2⟩ := dyLeft_bounds u
  simp only [dyI, Set.mem_Icc, dyLeft_append, List.length_append, pow_add] at hx ⊢
  have hp : (0 : ℝ) < (1 / 2) ^ s.length := by positivity
  constructor
  · nlinarith [hx.1]
  · nlinarith [hx.2]

/-- The level-`N` extensions of `s`. -/
def extN (s : List Bool) (N : ℕ) : Finset (List Bool) :=
  (strs (N - s.length)).map ⟨(s ++ ·), List.append_right_injective s⟩

lemma extN_sub (s : List Bool) (N : ℕ) (h : s.length ≤ N) : extN s N ⊆ strs N := by
  intro t ht
  simp only [extN, Finset.mem_map, Function.Embedding.coeFn_mk] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  rw [mem_strs] at hu ⊢
  simp [hu]; omega

lemma card_extN (s : List Bool) (N : ℕ) : (extN s N).card = 2 ^ (N - s.length) := by
  rw [extN, Finset.card_map, card_strs]

lemma mu_inter_ext (s : List Bool) (N : ℕ) (h : s.length ≤ N) (t : List Bool) (ht : t ∈ strs N) :
    unitMeasure.real (dyI t ∩ dyI s) = if t ∈ extN s N then (1 / 2 : ℝ) ^ N else 0 := by
  have hlen := (mem_strs N t).1 ht
  -- extensions
  have hext : ∀ t ∈ extN s N, unitMeasure.real (dyI t ∩ dyI s) = (1 / 2 : ℝ) ^ N := by
    intro t' ht'
    have h1 : t' ∈ strs N := extN_sub s N h ht'
    simp only [extN, Finset.mem_map, Function.Embedding.coeFn_mk] at ht'
    obtain ⟨u, hu, rfl⟩ := ht'
    rw [Set.inter_eq_left.2 (dyI_append_sub s u), mu_dyI, (mem_strs N _).1 h1]
  have hsplit := sum_mu_inter s N
  rw [← Finset.sum_sdiff (extN_sub s N h)] at hsplit
  rw [Finset.sum_congr rfl hext, Finset.sum_const, card_extN, nsmul_eq_mul] at hsplit
  have hpow : ((2 ^ (N - s.length) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ N = (1 / 2 : ℝ) ^ s.length := by
    have hN : N = (N - s.length) + s.length := by omega
    calc ((2 ^ (N - s.length) : ℕ) : ℝ) * (1 / 2 : ℝ) ^ N
        = (2 : ℝ) ^ (N - s.length) * ((1 / 2 : ℝ) ^ (N - s.length) * (1 / 2 : ℝ) ^ s.length) := by
          push_cast; rw [← pow_add, ← hN]
      _ = (1 / 2 : ℝ) ^ s.length := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [hpow, add_eq_right] at hsplit
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => measureReal_nonneg)).1 hsplit
  split_ifs with hte
  · exact hext t hte
  · exact hzero t (Finset.mem_sdiff.2 ⟨ht, hte⟩)

lemma intOver_split_ext (f : L1I) (s : List Bool) (N : ℕ) (h : s.length ≤ N) :
    keyEff s f = ∑ t ∈ extN s N, keyEff t f := by
  have hsp := dyadic_split (f : ℝ → ℝ) (L1.integrable_coeFn f) (N - s.length) (dyLeft s)
    ((1 / 2 : ℝ) ^ s.length) (by positivity)
  show ∫ x in dyI s, (f : ℝ → ℝ) x ∂unitMeasure = _
  rw [dyI, hsp, extN, Finset.sum_map]
  refine Finset.sum_congr rfl (fun u hu => ?_)
  have hul := (mem_strs _ u).1 hu
  show _ = ∫ x in dyI (s ++ u), (f : ℝ → ℝ) x ∂unitMeasure
  rw [dyI, dyLeft_append, List.length_append, hul, pow_add]

/-! ### Dyadic functionals separate dyadic step functions -/

lemma span_zero (g : L1I) (hg : g ∈ Submodule.span ℝ (Set.range chiI)) (h0 : ∀ s, keyEff s g = 0) :
    g = 0 := by
  have key : ∀ v ∈ Submodule.span ℝ (Set.range chiI), ∃ h : ℝ → ℝ, Measurable h ∧
      (∃ C, ∀ x, ‖h x‖ ≤ C) ∧ ((v : ℝ → ℝ) =ᵐ[unitMeasure] h) ∧
      ∀ w : L1I, (∀ s, keyEff s w = 0) → ∫ x, h x * (w : ℝ → ℝ) x ∂unitMeasure = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨s, rfl⟩ := hx
      refine ⟨(dyI s).indicator (fun _ => (1 : ℝ)), (measurable_const.indicator (meas_dyI s)),
        ⟨1, fun x => ?_⟩, ?_, fun w hw => ?_⟩
      · by_cases hx : x ∈ dyI s <;> simp [hx]
      · exact indicatorConstLp_coeFn
      · have : (fun x => (dyI s).indicator (fun _ => (1 : ℝ)) x * (w : ℝ → ℝ) x) =
            (dyI s).indicator (fun x => (w : ℝ → ℝ) x) := by
          funext x; by_cases hx : x ∈ dyI s <;> simp [hx]
        rw [this, integral_indicator (meas_dyI s)]
        exact hw s
    | zero =>
      refine ⟨0, measurable_const, ⟨0, fun x => by simp⟩, Lp.coeFn_zero _ _ _, fun w _ => by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨h1, m1, ⟨C1, hC1⟩, e1, i1⟩ := hx
      obtain ⟨h2, m2, ⟨C2, hC2⟩, e2, i2⟩ := hy
      refine ⟨h1 + h2, m1.add m2, ⟨C1 + C2, fun x => ?_⟩, ?_, fun w hw => ?_⟩
      · exact le_trans (norm_add_le _ _) (add_le_add (hC1 x) (hC2 x))
      · filter_upwards [Lp.coeFn_add x y, e1, e2] with z hz hz1 hz2
        rw [hz, Pi.add_apply, hz1, hz2]; rfl
      · have j1 : Integrable (fun x => h1 x * (w : ℝ → ℝ) x) unitMeasure :=
          (L1.integrable_coeFn w).bdd_mul m1.aestronglyMeasurable (Filter.Eventually.of_forall hC1)
        have j2 : Integrable (fun x => h2 x * (w : ℝ → ℝ) x) unitMeasure :=
          (L1.integrable_coeFn w).bdd_mul m2.aestronglyMeasurable (Filter.Eventually.of_forall hC2)
        simp only [Pi.add_apply, add_mul]
        rw [integral_add j1 j2, i1 w hw, i2 w hw, add_zero]
    | smul c x _ hx =>
      obtain ⟨h1, m1, ⟨C1, hC1⟩, e1, i1⟩ := hx
      refine ⟨c • h1, m1.const_smul c, ⟨‖c‖ * C1, fun x => ?_⟩, ?_, fun w hw => ?_⟩
      · rw [Pi.smul_apply, norm_smul]; exact mul_le_mul_of_nonneg_left (hC1 x) (norm_nonneg _)
      · filter_upwards [Lp.coeFn_smul c x, e1] with z hz hz1
        rw [hz, Pi.smul_apply, hz1]; rfl
      · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [integral_const_mul, i1 w hw, mul_zero]
  obtain ⟨h, hm, ⟨C, hC⟩, he, hi⟩ := key g hg
  have hint : ∫ x, h x * (g : ℝ → ℝ) x ∂unitMeasure = 0 := hi g h0
  have hgg : ∫ x, (g : ℝ → ℝ) x * (g : ℝ → ℝ) x ∂unitMeasure = 0 := by
    rw [← hint]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx]
  have hjg : Integrable (fun x => (g : ℝ → ℝ) x * (g : ℝ → ℝ) x) unitMeasure := by
    have j : Integrable (fun x => h x * (g : ℝ → ℝ) x) unitMeasure :=
      (L1.integrable_coeFn g).bdd_mul hm.aestronglyMeasurable (Filter.Eventually.of_forall hC)
    refine j.congr ?_
    filter_upwards [he] with x hx
    rw [hx]
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _) hjg).1 hgg
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hz] with x hx
  simpa using hx

lemma chiI_refine (s : List Bool) (N : ℕ) (h : s.length ≤ N) :
    chiI s = ∑ t ∈ extN s N, chiI t := by
  rw [← sub_eq_zero]
  apply span_zero
  · apply Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self s))
    exact Submodule.sum_mem _ (fun t _ => Submodule.subset_span (Set.mem_range_self t))
  · intro r
    rw [map_sub, map_sum]
    have h1 : keyEff r (chiI s) = keyEff s (chiI r) := by
      rw [keyEff, keyEff, intOver_chiI _ (meas_dyI r), intOver_chiI _ (meas_dyI s), Set.inter_comm]
    have h2 : ∀ t, keyEff r (chiI t) = keyEff t (chiI r) := by
      intro t
      rw [keyEff, keyEff, intOver_chiI _ (meas_dyI r), intOver_chiI _ (meas_dyI t), Set.inter_comm]
    rw [h1, Finset.sum_congr rfl (fun t _ => h2 t), intOver_split_ext (chiI r) s N h, sub_self]

/-! ### Factorization of effects through level-`N` averages -/

/-- `F f = Σ_t 2^N (∫_{I_t} f) F(χ_t)`. -/
def KF (N : ℕ) (F : Module.Dual ℝ L1I) : Prop :=
  ∀ f : L1I, F f = ∑ t ∈ strs N, (2 : ℝ) ^ N * keyEff t f * F (chiI t)

lemma KF_add (N : ℕ) (F G : Module.Dual ℝ L1I) (a b : ℝ) (hF : KF N F) (hG : KF N G) :
    KF N (a • F + b • G) := by
  intro f
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hF f, hG f, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

lemma KF_sum (N : ℕ) (R : Finset (List Bool)) (F : List Bool → Module.Dual ℝ L1I)
    (hF : ∀ s ∈ R, KF N (F s)) : KF N (∑ s ∈ R, F s) := by
  intro f
  simp only [LinearMap.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun s hs => hF s hs f)

lemma KF_keyEff (s : List Bool) (N : ℕ) (h : s.length ≤ N) : KF N (keyEff s) := by
  intro f
  have hv : ∀ t ∈ strs N, (2 : ℝ) ^ N * keyEff t f * keyEff s (chiI t) =
      if t ∈ extN s N then keyEff t f else 0 := by
    intro t ht
    have e1 : keyEff s (chiI t) = unitMeasure.real (dyI t ∩ dyI s) := intOver_chiI _ (meas_dyI s) t
    rw [e1, mu_inter_ext s N h t ht]
    split_ifs
    · rw [mul_comm, ← mul_assoc, ← mul_pow]; norm_num
    · ring
  rw [Finset.sum_congr rfl hv, Finset.sum_ite_mem, Finset.inter_eq_right.2 (extN_sub s N h)]
  exact intOver_split_ext f s N h

lemma KF_E (F : Module.Dual ℝ L1I) (hF : F ∈ keySystem.E) : ∃ N₀, ∀ N ≥ N₀, KF N F := by
  refine convexHull_le_of_gen _ (fun F => ∃ N₀, ∀ N ≥ N₀, KF N F) ?_ ?_ F hF
  · intro x hx y hy a b ha hb hab
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    exact ⟨max N₁ N₂, fun N hN => KF_add N x y a b (h₁ N (le_of_max_le_left hN))
      (h₂ N (le_of_max_le_right hN))⟩
  · rintro g ⟨m, R, hR, rfl⟩
    exact ⟨m, fun N hN => KF_sum N R _ (fun s hs => KF_keyEff s N (by rw [hR s hs]; exact hN))⟩

/-- `G (g, c) = Σ_u 2^N (∫_{I_u} g) G(χ_u, 0) + c G(0, 1)`. -/
def LF (N : ℕ) (G : Module.Dual ℝ (L1I × ℝ)) : Prop :=
  ∀ (g : L1I) (c : ℝ), G (g, c) = ∑ u ∈ strs N, (2 : ℝ) ^ N * keyEff u g * G (chiI u, 0) + c * G (0, 1)

lemma LF_add (N : ℕ) (F G : Module.Dual ℝ (L1I × ℝ)) (a b : ℝ) (hF : LF N F) (hG : LF N G) :
    LF N (a • F + b • G) := by
  intro g c
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hF g c, hG g c]
  simp only [mul_add, Finset.mul_sum]
  rw [show ∀ (A B C D : ℝ), A + C + (B + D) = (A + B) + (C + D) from fun A B C D => by ring,
    ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl (fun t _ => ?_); ring
  · ring

lemma LF_lockOpen (s : List Bool) (N : ℕ) (h : s.length ≤ N) : LF N (lockOpen s) := by
  intro g c
  have e : ∀ (g : L1I) (c : ℝ), lockOpen s (g, c) = (2 : ℝ) ^ s.length * keyEff s g := by
    intro g c; simp [lockOpen, keyEff]
  simp only [e, map_zero, mul_zero, add_zero]
  rw [KF_keyEff s N h g, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  ring

lemma LF_lockUnit (N : ℕ) : LF N lockUnit := by
  intro g c
  simp [lockUnit]

lemma LF_E (G : Module.Dual ℝ (L1I × ℝ)) (hG : G ∈ lockSystem.E) : ∃ N₀, ∀ N ≥ N₀, LF N G := by
  refine convexHull_le_of_gen _ (fun G => ∃ N₀, ∀ N ≥ N₀, LF N G) ?_ ?_ G hG
  · intro x hx y hy a b ha hb hab
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    exact ⟨max N₁ N₂, fun N hN => LF_add N x y a b (h₁ N (le_of_max_le_left hN))
      (h₂ N (le_of_max_le_right hN))⟩
  · rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨s.length, fun N hN => LF_lockOpen s N hN⟩
    · refine ⟨s.length, fun N hN => ?_⟩
      have := LF_add N lockUnit (lockOpen s) 1 (-1) (LF_lockUnit N) (LF_lockOpen s N hN)
      have e : (1 : ℝ) • lockUnit + (-1 : ℝ) • lockOpen s = lockClosed s := by
        apply LinearMap.ext; intro x
        simp only [LinearMap.add_apply, LinearMap.smul_apply, lockClosed, LinearMap.sub_apply, smul_eq_mul]
        ring
      rw [e] at this
      exact this

/-! ### The key and lock systems satisfy Definition C.1 -/

lemma keyS_span (k : L1I) (hk : k ∈ keySystem.S) : k ∈ Submodule.span ℝ (Set.range chiI) := by
  refine convexHull_le_of_gen _ (fun k => k ∈ Submodule.span ℝ (Set.range chiI)) ?_ ?_ k hk
  · exact (Submodule.span ℝ (Set.range chiI)).convex
  · rintro g ⟨s, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))

lemma lockS_span (f : L1I) (hf : f ∈ convexHull ℝ (Set.range chiI ∪ {0})) :
    f ∈ Submodule.span ℝ (Set.range chiI) := by
  refine convexHull_le_of_gen _ (fun k => k ∈ Submodule.span ℝ (Set.range chiI)) ?_ ?_ f hf
  · exact (Submodule.span ℝ (Set.range chiI)).convex
  · rintro g (hg | hg)
    · exact Submodule.subset_span hg
    · rw [Set.mem_singleton_iff] at hg; subst hg; exact Submodule.zero_mem _

lemma keyEff_mem (s : List Bool) : keyEff s ∈ keySystem.E :=
  subset_convexHull ℝ _ ⟨s.length, {s}, by simp, by simp⟩

lemma kSt_chiI (t : List Bool) (N : ℕ) (ht : t ∈ strs N) (F : Module.Dual ℝ L1I) :
    F (chiI t) = (1 / 2 : ℝ) ^ N * F (kSt t) := by
  rw [kSt, map_smul, smul_eq_mul, (mem_strs N t).1 ht, ← mul_assoc, ← mul_pow]
  norm_num

lemma keyE_vals (e : Module.Dual ℝ L1I) (he : e ∈ keySystem.E) (ω : L1I) (hω : ω ∈ keySystem.S) :
    e ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine convexHull_le_of_gen _ (fun e : Module.Dual ℝ L1I => e ω ∈ Set.Icc (0 : ℝ) 1) ?_ ?_ e he
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith
  · rintro g ⟨m, R, hR, rfl⟩
    rw [LinearMap.sum_apply]
    have hsub : R ⊆ strs m := fun s hs => (mem_strs m s).2 (hR s hs)
    constructor
    · exact Finset.sum_nonneg (fun s _ => keyEff_S_nonneg s ω hω)
    · calc ∑ s ∈ R, keyEff s ω ≤ ∑ s ∈ strs m, keyEff s ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => keyEff_S_nonneg s ω hω)
        _ = keyUnit ω := by rw [keyUnit_eq_sum m, LinearMap.sum_apply]
        _ = 1 := keyS_unit ω hω

lemma key_C1 (ω₁ ω₂ : L1I) (h₁ : ω₁ ∈ keySystem.S) (h₂ : ω₂ ∈ keySystem.S)
    (heq : ∀ e : Module.Dual ℝ L1I, e ∈ keySystem.E → e ω₁ = e ω₂) : ω₁ = ω₂ := by
  have hz := span_zero (ω₁ - ω₂) (Submodule.sub_mem _ (keyS_span ω₁ h₁) (keyS_span ω₂ h₂))
    (fun s => by rw [map_sub, heq _ (keyEff_mem s), sub_self])
  exact sub_eq_zero.1 hz

lemma key_C2 (e₁ e₂ : Module.Dual ℝ L1I) (h₁ : e₁ ∈ keySystem.E) (h₂ : e₂ ∈ keySystem.E)
    (heq : ∀ ω : L1I, ω ∈ keySystem.S → e₁ ω = e₂ ω) : e₁ = e₂ := by
  obtain ⟨N₁, hN₁⟩ := KF_E e₁ h₁
  obtain ⟨N₂, hN₂⟩ := KF_E e₂ h₂
  set N := max N₁ N₂
  apply LinearMap.ext
  intro f
  rw [hN₁ N (le_max_left _ _) f, hN₂ N (le_max_right _ _) f]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [kSt_chiI t N ht e₁, kSt_chiI t N ht e₂, heq _ (kSt_mem t)]

lemma key_system : keySystem.IsSystem := by
  refine ⟨convex_convexHull ℝ _, ?_, fun e he ω hω => keyE_vals e he ω hω,
    fun ω₁ h₁ ω₂ h₂ heq => key_C1 ω₁ ω₂ h₁ h₂ heq, fun e₁ h₁ e₂ h₂ heq => key_C2 e₁ e₂ h₁ h₂ heq⟩
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact keyS_unit k hk
  · rintro rfl; exact ⟨kSt [], kSt_mem [], keyUnit_kSt []⟩

lemma lockOpen_memE (s : List Bool) : lockOpen s ∈ lockSystem.E :=
  subset_convexHull ℝ _ (Or.inl ⟨s, rfl⟩)

lemma lockS_convex : Convex ℝ {v : L1I × ℝ | v.2 = 1 ∧ v.1 ∈ convexHull ℝ (Set.range chiI ∪ {0})} := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, (convex_convexHull ℝ _) hx.2 hy.2 ha hb hab⟩
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hx.1, hy.1, mul_one, hab]

lemma lockE_vals (e : Module.Dual ℝ (L1I × ℝ)) (he : e ∈ lockSystem.E) (l : L1I × ℝ)
    (hl : l ∈ lockSystem.S) : e l ∈ Set.Icc (0 : ℝ) 1 := by
  refine convexHull_le_of_gen _ (fun e : Module.Dual ℝ (L1I × ℝ) => e l ∈ Set.Icc (0 : ℝ) 1) ?_ ?_ e he
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith
  · rintro g (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact lockOpen_S s l hl
    · have h := lockOpen_S s l hl
      have hu : lockUnit l = 1 := hl.1
      simp only [Set.mem_Icc, lockClosed, LinearMap.sub_apply, hu]
      constructor <;> linarith [h.1, h.2]

lemma lock_C1 (l₁ l₂ : L1I × ℝ) (h₁ : l₁ ∈ lockSystem.S) (h₂ : l₂ ∈ lockSystem.S)
    (heq : ∀ e : Module.Dual ℝ (L1I × ℝ), e ∈ lockSystem.E → e l₁ = e l₂) : l₁ = l₂ := by
  have hf : l₁.1 = l₂.1 := by
    have hz := span_zero (l₁.1 - l₂.1) (Submodule.sub_mem _ (lockS_span _ h₁.2) (lockS_span _ h₂.2))
      (fun s => by
        have h := heq _ (lockOpen_memE s)
        have e : ∀ l : L1I × ℝ, lockOpen s l = (2 : ℝ) ^ s.length * keyEff s l.1 := by
          intro l; simp [lockOpen, keyEff]
        rw [e, e] at h
        have h2 : (2 : ℝ) ^ s.length ≠ 0 := by positivity
        rw [map_sub, mul_left_cancel₀ h2 h, sub_self])
    exact sub_eq_zero.1 hz
  exact Prod.ext hf (h₁.1.trans h₂.1.symm)

lemma lock_C2 (e₁ e₂ : Module.Dual ℝ (L1I × ℝ)) (h₁ : e₁ ∈ lockSystem.E) (h₂ : e₂ ∈ lockSystem.E)
    (heq : ∀ l : L1I × ℝ, l ∈ lockSystem.S → e₁ l = e₂ l) : e₁ = e₂ := by
  obtain ⟨N₁, hN₁⟩ := LF_E e₁ h₁
  obtain ⟨N₂, hN₂⟩ := LF_E e₂ h₂
  set N := max N₁ N₂
  apply LinearMap.ext
  rintro ⟨g, c⟩
  rw [hN₁ N (le_max_left _ _) g c, hN₂ N (le_max_right _ _) g c]
  have h0 : ∀ e : Module.Dual ℝ (L1I × ℝ), e ((0 : L1I), (1 : ℝ)) = e lSt0 := fun e => rfl
  have hu : ∀ (e : Module.Dual ℝ (L1I × ℝ)) u, e (chiI u, (0 : ℝ)) = e (lSt u) - e lSt0 := by
    intro e u
    rw [← map_sub]; congr 1; simp [lSt, lSt0]
  simp only [h0, hu, heq _ lSt0_mem, heq _ (lSt_mem _)]

lemma lock_system : lockSystem.IsSystem := by
  refine ⟨?_, ?_, fun e he l hl => lockE_vals e he l hl, fun l₁ h₁ l₂ h₂ heq => lock_C1 l₁ l₂ h₁ h₂ heq,
    fun e₁ h₁ e₂ h₂ heq => lock_C2 e₁ e₂ h₁ h₂ heq⟩
  · exact lockS_convex
  · ext y
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, hl, rfl⟩; exact hl.1
    · rintro rfl; exact ⟨lSt0, lSt0_mem, rfl⟩

/-! ### The composite: separation of effects by states (C.2) -/

abbrev VKL := L1I ⊗[ℝ] (L1I × ℝ)

lemma KF_zero (N : ℕ) : KF N 0 := by
  intro f; simp

lemma LF_zero (N : ℕ) : LF N 0 := by
  intro g c; simp

lemma KF_finsum (N : ℕ) {n : ℕ} (c : Fin n → ℝ) (F : Fin n → Module.Dual ℝ L1I)
    (h : ∀ i, KF N (F i)) : KF N (∑ i, c i • F i) := by
  induction n with
  | zero => simpa using KF_zero N
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have := KF_add N (F 0) (∑ i : Fin n, c i.succ • F i.succ) (c 0) 1 (h 0)
      (ih (fun i => c i.succ) (fun i => F i.succ) (fun i => h i.succ))
    rwa [one_smul] at this

lemma LF_finsum (N : ℕ) {n : ℕ} (c : Fin n → ℝ) (F : Fin n → Module.Dual ℝ (L1I × ℝ))
    (h : ∀ i, LF N (F i)) : LF N (∑ i, c i • F i) := by
  induction n with
  | zero => simpa using LF_zero N
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have := LF_add N (F 0) (∑ i : Fin n, c i.succ • F i.succ) (c 0) 1 (h 0)
      (ih (fun i => c i.succ) (fun i => F i.succ) (fun i => h i.succ))
    rwa [one_smul] at this

lemma KF_keyUnit (N : ℕ) : KF N keyUnit := by
  have h : keyUnit = keyEff [] := by
    apply LinearMap.ext; intro f
    show ∫ x in Set.Icc 0 1, (f : ℝ → ℝ) x ∂unitMeasure = ∫ x in dyI [], (f : ℝ → ℝ) x ∂unitMeasure
    simp [dyI, dyLeft]
  rw [h]; exact KF_keyEff [] N (Nat.zero_le N)

lemma KF_eq (N : ℕ) (F₁ F₂ : Module.Dual ℝ L1I) (h₁ : KF N F₁) (h₂ : KF N F₂)
    (heq : ∀ t ∈ strs N, F₁ (kSt t) = F₂ (kSt t)) : F₁ = F₂ := by
  apply LinearMap.ext
  intro f
  rw [h₁ f, h₂ f]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [kSt_chiI t N ht F₁, kSt_chiI t N ht F₂, heq t ht]

lemma LF_eq (N : ℕ) (G₁ G₂ : Module.Dual ℝ (L1I × ℝ)) (h₁ : LF N G₁) (h₂ : LF N G₂)
    (heq0 : G₁ lSt0 = G₂ lSt0) (heq : ∀ u ∈ strs N, G₁ (lSt u) = G₂ (lSt u)) : G₁ = G₂ := by
  apply LinearMap.ext
  rintro ⟨g, c⟩
  rw [h₁ g c, h₂ g c]
  have h0 : ∀ e : Module.Dual ℝ (L1I × ℝ), e ((0 : L1I), (1 : ℝ)) = e lSt0 := fun e => rfl
  have hu : ∀ (e : Module.Dual ℝ (L1I × ℝ)) u, e (chiI u, (0 : ℝ)) = e (lSt u) - e lSt0 := by
    intro e u
    rw [← map_sub]; congr 1; simp [lSt, lSt0]
  rw [h0, h0, heq0]
  congr 1
  refine Finset.sum_congr rfl (fun u hu' => ?_)
  rw [hu, hu, heq u hu', heq0]



/-- `f ↦ E(f ⊗ x)`. -/
noncomputable def slK (E : Module.Dual ℝ VKL) (x : L1I × ℝ) : Module.Dual ℝ L1I :=
  E.comp ((TensorProduct.mk ℝ L1I (L1I × ℝ)).flip x)

/-- `x ↦ E(f ⊗ x)`. -/
noncomputable def slL (E : Module.Dual ℝ VKL) (f : L1I) : Module.Dual ℝ (L1I × ℝ) :=
  E.comp (TensorProduct.mk ℝ L1I (L1I × ℝ) f)

lemma slK_apply (E : Module.Dual ℝ VKL) (x : L1I × ℝ) (f : L1I) : slK E x f = E (f ⊗ₜ[ℝ] x) := rfl
lemma slL_apply (E : Module.Dual ℝ VKL) (f : L1I) (x : L1I × ℝ) : slL E f x = E (f ⊗ₜ[ℝ] x) := rfl

lemma slices_E (E : Module.Dual ℝ VKL) (hE : E ∈ keyLockSystem.E) :
    ∃ N₀, ∀ N ≥ N₀, (∀ x, KF N (slK E x)) ∧ (∀ f, LF N (slL E f)) := by
  obtain ⟨_, n, p, eK, eL, hmem, hform⟩ := hE
  have hK : ∀ i, ∃ N₀, ∀ N ≥ N₀, KF N (eK i) := fun i => KF_E (eK i) (hmem i).2.1
  have hL : ∀ i, ∃ N₀, ∀ N ≥ N₀, LF N (eL i) := fun i => LF_E (eL i) (hmem i).2.2
  choose NK hNK using hK
  choose NL hNL using hL
  set N₀ := Finset.univ.sup (fun i => max (NK i) (NL i)) with hN₀
  have hle : ∀ i, max (NK i) (NL i) ≤ N₀ := fun i => Finset.le_sup (f := fun i => max (NK i) (NL i))
    (Finset.mem_univ i)
  have hKi : ∀ N ≥ N₀, ∀ i, KF N (eK i) := fun N hN i =>
    hNK i N (le_trans (le_max_left _ _) (le_trans (hle i) hN))
  have hLi : ∀ N ≥ N₀, ∀ i, LF N (eL i) := fun N hN i =>
    hNL i N (le_trans (le_max_right _ _) (le_trans (hle i) hN))
  have eS_K : ∀ x, slK (∑ i, p i • dualTensor (eK i) (eL i)) x = ∑ i, (p i * eL i x) • eK i := by
    intro x; apply LinearMap.ext; intro f
    rw [slK_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [LinearMap.smul_apply, dualTensor_tmul, smul_eq_mul]; ring
  have eS_L : ∀ f, slL (∑ i, p i • dualTensor (eK i) (eL i)) f = ∑ i, (p i * eK i f) • eL i := by
    intro f; apply LinearMap.ext; intro x
    rw [slL_apply, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [LinearMap.smul_apply, dualTensor_tmul, smul_eq_mul]; ring
  refine ⟨N₀, fun N hN => ?_⟩
  rcases hform with h | h
  · rw [h]
    exact ⟨fun x => by rw [eS_K]; exact KF_finsum N _ _ (hKi N hN),
      fun f => by rw [eS_L]; exact LF_finsum N _ _ (hLi N hN)⟩
  · rw [h]
    refine ⟨fun x => ?_, fun f => ?_⟩
    · have e : slK (dualTensor keyUnit lockUnit - ∑ i, p i • dualTensor (eK i) (eL i)) x =
          (lockUnit x) • keyUnit + (-1 : ℝ) • ∑ i, (p i * eL i x) • eK i := by
        rw [← eS_K]; apply LinearMap.ext; intro f
        simp only [slK_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          dualTensor_tmul, smul_eq_mul]; ring
      rw [e]
      exact KF_add N _ _ _ _ (KF_keyUnit N) (KF_finsum N _ _ (hKi N hN))
    · have e : slL (dualTensor keyUnit lockUnit - ∑ i, p i • dualTensor (eK i) (eL i)) f =
          (keyUnit f) • lockUnit + (-1 : ℝ) • ∑ i, (p i * eK i f) • eL i := by
        rw [← eS_L]; apply LinearMap.ext; intro x
        simp only [slL_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          dualTensor_tmul, smul_eq_mul]; ring
      rw [e]
      exact LF_add N _ _ _ _ (LF_lockUnit N) (LF_finsum N _ _ (hLi N hN))

lemma kl_C2 (E₁ E₂ : Module.Dual ℝ VKL) (h₁ : E₁ ∈ keyLockSystem.E) (h₂ : E₂ ∈ keyLockSystem.E)
    (heq : ∀ ω : VKL, ω ∈ keyLockSystem.S → E₁ ω = E₂ ω) : E₁ = E₂ := by
  obtain ⟨N₁, hN₁⟩ := slices_E E₁ h₁
  obtain ⟨N₂, hN₂⟩ := slices_E E₂ h₂
  set N := max N₁ N₂
  obtain ⟨hK₁, hL₁⟩ := hN₁ N (le_max_left _ _)
  obtain ⟨hK₂, hL₂⟩ := hN₂ N (le_max_right _ _)
  have hS : ∀ k l, k ∈ keySystem.S → l ∈ lockSystem.S → E₁ (k ⊗ₜ[ℝ] l) = E₂ (k ⊗ₜ[ℝ] l) :=
    fun k l hk hl => heq _ (subset_convexHull ℝ _ ⟨k, hk, l, hl, rfl⟩)
  -- step 1: on lock states
  have step1 : ∀ l ∈ lockSystem.S, slK E₁ l = slK E₂ l := by
    intro l hl
    exact KF_eq N _ _ (hK₁ l) (hK₂ l) (fun t _ => hS _ _ (kSt_mem t) hl)
  -- step 2: all slices in the lock variable
  have step2 : ∀ f, slL E₁ f = slL E₂ f := by
    intro f
    apply LF_eq N _ _ (hL₁ f) (hL₂ f)
    · rw [slL_apply, slL_apply, ← slK_apply, ← slK_apply, step1 _ lSt0_mem]
    · intro u _
      rw [slL_apply, slL_apply, ← slK_apply, ← slK_apply, step1 _ (lSt_mem u)]
  apply TensorProduct.ext'
  intro f x
  rw [← slL_apply, ← slL_apply, step2 f]

/-! ### The composite: separation of states by effects (C.1) -/

/-- Reconstruction of a vector from its level-`N` product coordinates. -/
noncomputable def recN (N : ℕ) : VKL →ₗ[ℝ] VKL :=
  ∑ t ∈ strs N, ∑ u ∈ strs N, (dualTensor (keyEff t) (lockOpen u)).smulRight
      (((2 : ℝ) ^ N) • (chiI t ⊗ₜ[ℝ] (chiI u, (0 : ℝ)))) +
    ∑ t ∈ strs N, (dualTensor (keyEff t) lockUnit).smulRight
      (((2 : ℝ) ^ N) • (chiI t ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))))

lemma recN_apply (N : ℕ) (w : VKL) : recN N w =
    ∑ t ∈ strs N, ∑ u ∈ strs N, (dualTensor (keyEff t) (lockOpen u) w * (2 : ℝ) ^ N) •
      (chiI t ⊗ₜ[ℝ] (chiI u, (0 : ℝ))) +
    ∑ t ∈ strs N, (dualTensor (keyEff t) lockUnit w * (2 : ℝ) ^ N) •
      (chiI t ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) := by
  simp only [recN, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, smul_smul]

lemma keyEff_chiI (t s : List Bool) (N : ℕ) (hs : s.length ≤ N) (ht : t ∈ strs N) :
    keyEff t (chiI s) = if t ∈ extN s N then (1 / 2 : ℝ) ^ N else 0 := by
  have e : keyEff t (chiI s) = unitMeasure.real (dyI t ∩ dyI s) := by
    rw [keyEff, intOver_chiI _ (meas_dyI t), Set.inter_comm]
  rw [e, mu_inter_ext s N hs t ht]

lemma sum_ext_chiI (s : List Bool) (N : ℕ) (hs : s.length ≤ N) (F : List Bool → VKL) :
    ∑ t ∈ strs N, (if t ∈ extN s N then (1 / 2 : ℝ) ^ N else 0) • F t =
      ((1 / 2 : ℝ) ^ N) • ∑ t ∈ extN s N, F t := by
  rw [Finset.smul_sum]
  simp only [ite_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (extN_sub s N hs)]

lemma recN_gen1 (s s' : List Bool) (N : ℕ) (hs : s.length ≤ N) (hs' : s'.length ≤ N) :
    recN N (chiI s ⊗ₜ[ℝ] (chiI s', (0 : ℝ))) = chiI s ⊗ₜ[ℝ] (chiI s', (0 : ℝ)) := by
  rw [recN_apply]
  have hU : ∀ t, dualTensor (keyEff t) lockUnit (chiI s ⊗ₜ[ℝ] (chiI s', (0 : ℝ))) = 0 := by
    intro t; rw [dualTensor_tmul]; simp [lockUnit]
  simp only [hU, zero_mul, zero_smul, Finset.sum_const_zero, add_zero]
  have hO : ∀ t ∈ strs N, ∀ u ∈ strs N,
      dualTensor (keyEff t) (lockOpen u) (chiI s ⊗ₜ[ℝ] (chiI s', (0 : ℝ))) * (2 : ℝ) ^ N =
      (if t ∈ extN s N then (1 / 2 : ℝ) ^ N else 0) * (if u ∈ extN s' N then (2 : ℝ) ^ N else 0) := by
    intro t ht u hu
    rw [dualTensor_tmul, keyEff_chiI t s N hs ht]
    have e : lockOpen u (chiI s', (0 : ℝ)) = (2 : ℝ) ^ N * keyEff u (chiI s') := by
      simp [lockOpen, keyEff, (mem_strs N u).1 hu]
    rw [e, keyEff_chiI u s' N hs' hu]
    have h2' : (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ N = 1 := by rw [← mul_pow]; norm_num
    split_ifs
    · linear_combination ((1 / 2 : ℝ) ^ N * 2 ^ N) * h2'
    all_goals simp
  rw [Finset.sum_congr rfl (fun t ht => Finset.sum_congr rfl (fun u hu => by rw [hO t ht u hu]))]
  simp only [mul_smul]
  rw [show (∑ t ∈ strs N, ∑ u ∈ strs N, (if t ∈ extN s N then (1 / 2 : ℝ) ^ N else 0) •
      (if u ∈ extN s' N then (2 : ℝ) ^ N else 0) • (chiI t ⊗ₜ[ℝ] (chiI u, (0 : ℝ)))) =
      ∑ t ∈ strs N, (if t ∈ extN s N then (1 / 2 : ℝ) ^ N else 0) •
        (chiI t ⊗ₜ[ℝ] (((2 : ℝ) ^ N) • ∑ u ∈ extN s' N, (chiI u, (0 : ℝ)))) by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [← Finset.smul_sum]
    congr 1
    rw [Finset.smul_sum, TensorProduct.tmul_sum]
    simp only [ite_smul, zero_smul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (extN_sub s' N hs')]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [TensorProduct.tmul_smul]]
  rw [sum_ext_chiI s N hs (fun t => chiI t ⊗ₜ[ℝ] (((2 : ℝ) ^ N) • ∑ u ∈ extN s' N, (chiI u, (0 : ℝ))))]
  rw [← TensorProduct.sum_tmul, ← chiI_refine s N hs, TensorProduct.tmul_smul, smul_smul, ← mul_pow]
  norm_num
  congr 1
  apply Prod.ext
  · rw [Prod.fst_sum]; exact (chiI_refine s' N hs').symm
  · rw [Prod.snd_sum]; simp

lemma recN_gen2 (s : List Bool) (N : ℕ) (hs : s.length ≤ N) :
    recN N (chiI s ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) = chiI s ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ)) := by
  rw [recN_apply]
  have hO : ∀ t u, dualTensor (keyEff t) (lockOpen u) (chiI s ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) = 0 := by
    intro t u; rw [dualTensor_tmul]; simp [lockOpen]
  simp only [hO, zero_mul, zero_smul, Finset.sum_const_zero, zero_add]
  have hU : ∀ t ∈ strs N, dualTensor (keyEff t) lockUnit (chiI s ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) *
      (2 : ℝ) ^ N = if t ∈ extN s N then 1 else 0 := by
    intro t ht
    rw [dualTensor_tmul, keyEff_chiI t s N hs ht]
    have hl : lockUnit ((0 : L1I), (1 : ℝ)) = 1 := rfl
    rw [hl, mul_one]
    split_ifs
    · rw [← mul_pow]; norm_num
    · simp
  rw [Finset.sum_congr rfl (fun t ht => by rw [hU t ht])]
  simp only [ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (extN_sub s N hs), ← TensorProduct.sum_tmul,
    ← chiI_refine s N hs]

/-- Vectors recovered from their product coordinates at all large levels. -/
def Good (w : VKL) : Prop := ∃ N₀, ∀ N ≥ N₀, recN N w = w

lemma Good_lin (x y : VKL) (a b : ℝ) (hx : Good x) (hy : Good y) : Good (a • x + b • y) := by
  obtain ⟨N₁, h₁⟩ := hx
  obtain ⟨N₂, h₂⟩ := hy
  exact ⟨max N₁ N₂, fun N hN => by
    rw [map_add, map_smul, map_smul, h₁ N (le_of_max_le_left hN), h₂ N (le_of_max_le_right hN)]⟩

lemma Good_zero : Good 0 := ⟨0, fun N _ => map_zero _⟩

lemma Good_tmul1 (a : L1I) (ha : a ∈ Submodule.span ℝ (Set.range chiI)) (b : L1I)
    (hb : b ∈ Submodule.span ℝ (Set.range chiI)) : Good (a ⊗ₜ[ℝ] (b, (0 : ℝ))) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s', rfl⟩ := hy
      exact ⟨max s.length s'.length, fun N hN =>
        recN_gen1 s s' N (le_of_max_le_left hN) (le_of_max_le_right hN)⟩
    | zero =>
      have : chiI s ⊗ₜ[ℝ] ((0 : L1I), (0 : ℝ)) = 0 := by
        rw [show ((0 : L1I), (0 : ℝ)) = (0 : L1I × ℝ) from rfl, TensorProduct.tmul_zero]
      rw [this]; exact Good_zero
    | add y z _ _ hy hz =>
      have e : chiI s ⊗ₜ[ℝ] (y + z, (0 : ℝ)) = (1 : ℝ) • (chiI s ⊗ₜ[ℝ] (y, (0 : ℝ))) +
          (1 : ℝ) • (chiI s ⊗ₜ[ℝ] (z, (0 : ℝ))) := by
        rw [one_smul, one_smul, ← TensorProduct.tmul_add]; congr 1; simp
      rw [e]; exact Good_lin _ _ _ _ hy hz
    | smul c y _ hy =>
      have e : chiI s ⊗ₜ[ℝ] (c • y, (0 : ℝ)) = c • (chiI s ⊗ₜ[ℝ] (y, (0 : ℝ))) + (0 : ℝ) • 0 := by
        rw [zero_smul, add_zero, ← TensorProduct.tmul_smul]; congr 1; simp
      rw [e]; exact Good_lin _ _ _ _ hy Good_zero
  | zero => rw [TensorProduct.zero_tmul]; exact Good_zero
  | add x y _ _ hx hy =>
    have e : (x + y) ⊗ₜ[ℝ] (b, (0 : ℝ)) = (1 : ℝ) • (x ⊗ₜ[ℝ] (b, (0 : ℝ))) +
        (1 : ℝ) • (y ⊗ₜ[ℝ] (b, (0 : ℝ))) := by
      rw [one_smul, one_smul, TensorProduct.add_tmul]
    rw [e]; exact Good_lin _ _ _ _ hx hy
  | smul c x _ hx =>
    have e : (c • x) ⊗ₜ[ℝ] (b, (0 : ℝ)) = c • (x ⊗ₜ[ℝ] (b, (0 : ℝ))) + (0 : ℝ) • 0 := by
      rw [zero_smul, add_zero, TensorProduct.smul_tmul']
    rw [e]; exact Good_lin _ _ _ _ hx Good_zero

lemma Good_tmul2 (a : L1I) (ha : a ∈ Submodule.span ℝ (Set.range chiI)) :
    Good (a ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact ⟨s.length, fun N hN => recN_gen2 s N hN⟩
  | zero => rw [TensorProduct.zero_tmul]; exact Good_zero
  | add x y _ _ hx hy =>
    have e : (x + y) ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ)) = (1 : ℝ) • (x ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) +
        (1 : ℝ) • (y ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) := by
      rw [one_smul, one_smul, TensorProduct.add_tmul]
    rw [e]; exact Good_lin _ _ _ _ hx hy
  | smul c x _ hx =>
    have e : (c • x) ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ)) = c • (x ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) + (0 : ℝ) • 0 := by
      rw [zero_smul, add_zero, TensorProduct.smul_tmul']
    rw [e]; exact Good_lin _ _ _ _ hx Good_zero

lemma Good_S (ω : VKL) (hω : ω ∈ convexHull ℝ {v : VKL |
      ∃ k : L1I, k ∈ keySystem.S ∧ ∃ l : L1I × ℝ, l ∈ lockSystem.S ∧ v = k ⊗ₜ[ℝ] l}) : Good ω := by
  refine convexHull_le_of_gen _ Good ?_ ?_ ω hω
  · intro x hx y hy a b ha hb hab
    exact Good_lin x y a b hx hy
  · rintro v ⟨k, hk, l, hl, rfl⟩
    have e : k ⊗ₜ[ℝ] l = (1 : ℝ) • (k ⊗ₜ[ℝ] (l.1, (0 : ℝ))) + (1 : ℝ) • (k ⊗ₜ[ℝ] ((0 : L1I), (1 : ℝ))) := by
      rw [one_smul, one_smul, ← TensorProduct.tmul_add]
      congr 1
      ext
      · simp
      · simp [hl.1]
    rw [e]
    exact Good_lin _ _ _ _ (Good_tmul1 k (keyS_span k hk) l.1 (lockS_span l.1 hl.2))
      (Good_tmul2 k (keyS_span k hk))

lemma prod_vals (F : Module.Dual ℝ L1I) (hF : F ∈ keySystem.E) (G : Module.Dual ℝ (L1I × ℝ))
    (hG : ∀ l : L1I × ℝ, l ∈ lockSystem.S → G l ∈ Set.Icc (0 : ℝ) 1) :
    ∀ v ∈ convexHull ℝ {v : VKL | ∃ k : L1I, k ∈ keySystem.S ∧ ∃ l : L1I × ℝ, l ∈ lockSystem.S ∧
      v = k ⊗ₜ[ℝ] l}, dualTensor F G v ∈ Set.Icc (0 : ℝ) 1 := by
  refine convexHull_le_of_gen _ _ ?_ ?_
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    constructor <;> nlinarith
  · rintro v ⟨k, hk, l, hl, rfl⟩
    rw [dualTensor_tmul]
    have h1 := keyE_vals F hF k hk
    have h2 := hG l hl
    simp only [Set.mem_Icc] at h1 h2 ⊢
    constructor <;> nlinarith

lemma P1_mem (t u : List Bool) : dualTensor (keyEff t) (lockOpen u) ∈ keyLockSystem.E := by
  refine ⟨fun v hv => prod_vals (keyEff t) (keyEff_mem t) (lockOpen u)
    (fun l hl => lockE_vals _ (lockOpen_memE u) l hl) v hv, 1, fun _ => 1, fun _ => keyEff t,
    fun _ => lockOpen u, fun _ => ⟨zero_le_one, keyEff_mem t, lockOpen_memE u⟩, Or.inl ?_⟩
  simp

lemma P2_mem (t : List Bool) : dualTensor (keyEff t) lockUnit ∈ keyLockSystem.E := by
  have hu : ∀ l : L1I × ℝ, l ∈ lockSystem.S → lockUnit l ∈ Set.Icc (0 : ℝ) 1 := by
    intro l hl
    have : lockUnit l = 1 := hl.1
    rw [this]; exact ⟨zero_le_one, le_refl _⟩
  refine ⟨fun v hv => prod_vals (keyEff t) (keyEff_mem t) lockUnit hu v hv, 2, fun _ => 1,
    fun _ => keyEff t, ![lockOpen [], lockClosed []], fun i => ⟨zero_le_one, keyEff_mem t, ?_⟩, Or.inl ?_⟩
  · fin_cases i
    · exact lockOpen_memE []
    · exact subset_convexHull ℝ _ (Or.inr ⟨[], rfl⟩)
  · rw [Fin.sum_univ_two]
    apply TensorProduct.ext'
    intro f x
    simp only [one_smul, LinearMap.add_apply, dualTensor_tmul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, lockClosed, LinearMap.sub_apply]
    ring

lemma kl_C1 (ω₁ ω₂ : VKL) (h₁ : ω₁ ∈ keyLockSystem.S) (h₂ : ω₂ ∈ keyLockSystem.S)
    (heq : ∀ E : Module.Dual ℝ VKL, E ∈ keyLockSystem.E → E ω₁ = E ω₂) : ω₁ = ω₂ := by
  have hG : Good ((1 : ℝ) • ω₁ + (-1 : ℝ) • ω₂) := Good_lin _ _ _ _ (Good_S ω₁ h₁) (Good_S ω₂ h₂)
  obtain ⟨N₀, hN₀⟩ := hG
  have hw := hN₀ N₀ le_rfl
  rw [recN_apply] at hw
  have c1 : ∀ t u, dualTensor (keyEff t) (lockOpen u) ((1 : ℝ) • ω₁ + (-1 : ℝ) • ω₂) = 0 := by
    intro t u
    rw [map_add, map_smul, map_smul, heq _ (P1_mem t u)]; simp
  have c2 : ∀ t, dualTensor (keyEff t) lockUnit ((1 : ℝ) • ω₁ + (-1 : ℝ) • ω₂) = 0 := by
    intro t
    rw [map_add, map_smul, map_smul, heq _ (P2_mem t)]; simp
  simp only [c1, c2, zero_mul, zero_smul, Finset.sum_const_zero, add_zero] at hw
  rw [one_smul, neg_one_smul, ← sub_eq_add_neg] at hw
  exact sub_eq_zero.1 hw.symm

lemma kl_unit (ω : VKL) (hω : ω ∈ keyLockSystem.S) : dualTensor keyUnit lockUnit ω = 1 := by
  refine convexHull_le_of_gen _ (fun ω : VKL => dualTensor keyUnit lockUnit ω = 1) ?_ ?_ ω hω
  · intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
    rw [hx, hy]; linarith
  · rintro v ⟨k, hk, l, hl, rfl⟩
    exact unit_prod k hk l hl

lemma kl_system : keyLockSystem.IsSystem := by
  refine ⟨convex_convexHull ℝ _, ?_, fun e he ω hω => he.1 ω hω,
    fun ω₁ h₁ ω₂ h₂ heq => kl_C1 ω₁ ω₂ h₁ h₂ heq, fun e₁ h₁ e₂ h₂ heq => kl_C2 e₁ e₂ h₁ h₂ heq⟩
  ext y
  simp only [Set.mem_image, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω, hω, rfl⟩; exact kl_unit ω hω
  · rintro rfl; exact ⟨_, om_mem, kl_unit _ om_mem⟩

lemma prod_mem_E (ea : Module.Dual ℝ L1I) (hea : ea ∈ keySystem.E) (eb : Module.Dual ℝ (L1I × ℝ))
    (heb : eb ∈ lockSystem.E) : dualTensor ea eb ∈ keyLockSystem.E := by
  refine ⟨fun v hv => prod_vals ea hea eb (fun l hl => lockE_vals eb heb l hl) v hv, 1, fun _ => 1,
    fun _ => ea, fun _ => eb, fun _ => ⟨zero_le_one, hea, heb⟩, Or.inl ?_⟩
  simp

lemma tmul_memS (a : L1I) (ha : a ∈ keySystem.S) (b : L1I × ℝ) (hb : b ∈ lockSystem.S) :
    (a ⊗ₜ[ℝ] b : VKL) ∈ keyLockSystem.S :=
  subset_convexHull ℝ _ ⟨a, ha, b, hb, rfl⟩

lemma keyLock_composite : keyLock.IsComposite := by
  refine ⟨key_system, lock_system, kl_system, fun a ha b hb => ?_, fun ea hea eb heb => ?_⟩
  · exact tmul_memS a ha b hb
  · exact ⟨prod_mem_E ea hea eb heb, fun a b => dualTensor_tmul ea eb a b⟩

lemma keyLock_tom : keyLock.AB.TomComplete keyLock.localMeas := by
  have hc := keyLock_composite
  have hX : keyLock.IsCompositeOnStates :=
    ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, fun ea hea eb heb =>
      ⟨(hc.2.2.2.2 ea hea eb heb).1, fun a _ b _ => (hc.2.2.2.2 ea hea eb heb).2 a b⟩⟩
  apply lemma_C_11 keyLock hX
  · intro v hv
    refine (convexHull_min ?_ (Submodule.span ℝ _).convex) hv
    rintro w ⟨k, hk, l, hl, rfl⟩
    exact Submodule.subset_span ⟨k, hk, l, hl, rfl⟩
  · refine ⟨⟨_, twoK_meas keyUnit keyUnit_mem⟩, fun ω₁ h₁ ω₂ h₂ heq => key_C1 ω₁ ω₂ h₁ h₂ ?_⟩
    intro e he
    exact heq _ (twoK_meas e he) ⟨0, Nat.zero_lt_two⟩
  · refine ⟨⟨_, twoL_meas (lockOpen []) lockOpen_mem⟩, fun l₁ h₁ l₂ h₂ heq => lock_C1 l₁ l₂ h₁ h₂ ?_⟩
    intro e he
    exact heq _ (twoL_meas e he) ⟨0, Nat.zero_lt_two⟩

end T9Aux

open T9Aux

theorem solution :
    ∃ X : GPTBipartite, X.IsComposite ∧ X.AB.TomComplete X.localMeas ∧
      ¬ X.AB.Fragile X.localMeas ∧ topOf (X.AB.dist X.localMeas) ≠ topOf X.AB.delta :=
  ⟨keyLock, keyLock_composite, keyLock_tom, lemma_C_13, proposition_C_12⟩
