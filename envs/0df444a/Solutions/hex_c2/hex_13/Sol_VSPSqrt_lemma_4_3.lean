-- Prove2me | solution 1 for VSPSqrt.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T23:02:11.178129+00:00
-- url     : https://prove2.me/submissions/d8fe77a1-ceb2-49a4-879f-336bc3ad767b

import Mathlib
import Definitions.hex_46.hex_06.Def_VSPSqrt_Component
import Definitions.hex_79.hex_e8.Def_VSPSqrt_Bulk
import Theorems.hex_1b.hex_da.Thm_VSPSqrt_proposition_7_5

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal RealInnerProductSpace

namespace VSPSqrt.Lemma43Aux
open VSPSqrt

/-- `u^T G v`. -/
def blk {n : ℕ} (u v : Vec n) (G : Mat n) : ℝ := ∑ i, ∑ j, u i * G i j * v j

/-- `G ↦ (G_{WW}, G_{EW})` in the orthonormal families `f` (of `W`) and `e` (of `E`). -/
noncomputable def Tmap {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) (G : Mat n) :
    Mat N × Vec (N * r) :=
  (fun a a' => blk (f a) (f a') G,
   WithLp.toLp 2 (fun d => blk (e (finProdFinEquiv.symm d).2) (f (finProdFinEquiv.symm d).1) G))

/-- Coordinates in the family `f`. -/
noncomputable def coords {n N : ℕ} (f : Fin N → Vec n) (z : Vec n) : Vec N :=
  WithLp.toLp 2 (fun a => ⟪f a, z⟫)

/-- The raw-array coordinate `(a, b)`. -/
def rawI (N D : ℕ) (e : Fin N × Fin N) : Fin (N * N + D) := Fin.castAdd D (finProdFinEquiv e)

/-- The vector coordinate `d`. -/
def vecI (N D : ℕ) (d : Fin D) : Fin (N * N + D) := Fin.natAdd (N * N) d

/-- The raw array of `x`. -/
def rawOf {N D : ℕ} (x : Vec (N * N + D)) : Fin N → Fin N → ℝ := fun a b => x (rawI N D (a, b))

/-- The vector part of `x`. -/
def vecOf {N D : ℕ} (x : Vec (N * N + D)) : Vec D := WithLp.toLp 2 (fun d => x (vecI N D d))

/-- `x ↦ (G, g)`. -/
noncomputable def Psi (N D : ℕ) (x : Vec (N * N + D)) : Mat N × Vec D :=
  (symOfRaw N (rawOf x), vecOf x)


lemma measurable_symOfRaw (N : ℕ) : Measurable (symOfRaw N) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold symOfRaw
  split_ifs <;> fun_prop

instance instProbGoe (N : ℕ) : IsProbabilityMeasure (goe N) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw N).aemeasurable

instance instProbGauss (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instGaussGauss (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma measurable_entry (N : ℕ) (a b : Fin N) : Measurable (fun G : Mat N => G a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

lemma measurable_rawOf (N D : ℕ) : Measurable (rawOf (N := N) (D := D)) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold rawOf; fun_prop

lemma measurable_vecOf (N D : ℕ) : Measurable (vecOf (N := N) (D := D)) := by
  unfold vecOf; fun_prop

lemma measurable_Psi (N D : ℕ) : Measurable (Psi N D) := by
  unfold Psi
  exact ((measurable_symOfRaw N).comp (measurable_rawOf N D)).prodMk (measurable_vecOf N D)

/-- Concatenation `ℝ^P × ℝ^D → ℝ^{P+D}`. -/
noncomputable def concat2 (P D : ℕ) (p : Vec P × Vec D) : Vec (P + D) :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2))

lemma concat2_left (P D : ℕ) (p : Vec P × Vec D) (j : Fin P) :
    concat2 P D p (Fin.castAdd D j) = p.1 j := Fin.append_left _ _ _

lemma concat2_right (P D : ℕ) (p : Vec P × Vec D) (j : Fin D) :
    concat2 P D p (Fin.natAdd P j) = p.2 j := Fin.append_right _ _ _

lemma measurable_concat2 (P D : ℕ) : Measurable (concat2 P D) := by
  have h1 : Measurable fun p : Vec P × Vec D => Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2) := by
    rw [measurable_pi_iff]
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; fun_prop
    · simp only [Fin.append_right]; fun_prop
  unfold concat2
  fun_prop

lemma charFun_gaussVec (n : ℕ) (t : Vec n) :
    charFun (gaussVec n) t = Complex.exp (-‖t‖ ^ 2 / 2) := charFun_stdGaussian t

lemma map_concat2 (P D : ℕ) :
    ((gaussVec P).prod (gaussVec D)).map (concat2 P D) = gaussVec (P + D) := by
  have : IsProbabilityMeasure (((gaussVec P).prod (gaussVec D)).map (concat2 P D)) :=
    Measure.isProbabilityMeasure_map (measurable_concat2 P D).aemeasurable
  apply Measure.ext_of_charFun
  funext u
  set u1 : Vec P := WithLp.toLp 2 (fun j => u (Fin.castAdd D j))
  set u2 : Vec D := WithLp.toLp 2 (fun j => u (Fin.natAdd P j))
  rw [charFun_apply, integral_map (measurable_concat2 P D).aemeasurable (by fun_prop)]
  have h : ∀ p : Vec P × Vec D, cexp (⟪concat2 P D p, u⟫ * I) =
      cexp (⟪p.1, u1⟫ * I) * cexp (⟪p.2, u2⟫ * I) := by
    intro p
    rw [← Complex.exp_add]; congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_add, concat2_left, concat2_right, u1, u2]
    push_cast
    ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : Vec P => cexp (⟪x, u1⟫ * I)) (fun x : Vec D => cexp (⟪x, u2⟫ * I))]
  simp_rw [← charFun_apply, charFun_gaussVec]
  rw [← Complex.exp_add]
  congr 1
  have keyR : ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add]
  have key : (‖u1‖ : ℂ) ^ 2 + (‖u2‖ : ℂ) ^ 2 = (‖u‖ : ℂ) ^ 2 := by exact_mod_cast keyR
  linear_combination (-1 / 2 : ℂ) * key

lemma map_ofLp_gauss (P : ℕ) :
    (gaussVec P).map WithLp.ofLp = Measure.pi (fun _ : Fin P => gaussianReal 0 1) := by
  have : IsProbabilityMeasure ((gaussVec P).map WithLp.ofLp) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  rw [← charFun_eq_pi_iff]
  intro t
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have : (WithLp.toLp 2 ∘ WithLp.ofLp : Vec P → Vec P) = id := by
    funext x; simp
  rw [this, Measure.map_id, charFun_gaussVec]
  simp only [charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hn : ((‖t‖ : ℝ) : ℂ) ^ 2 = ∑ x, ((t x : ℝ) : ℂ) ^ 2 := by
    rw [← ofReal_pow, EuclideanSpace.real_norm_sq_eq]; push_cast; rfl
  rw [hn, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

/-- Reshape `ℝ^{N*N}` into an array. -/
noncomputable def reshape (N : ℕ) (v : Vec (N * N)) : Fin N → Fin N → ℝ :=
  fun a b => v (finProdFinEquiv (a, b))

lemma map_reshape (N : ℕ) :
    (gaussVec (N * N)).map (reshape N) =
      Measure.pi (fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1) := by
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin N × Fin N => gaussianReal 0 1)
    (finProdFinEquiv (m := N) (n := N)).symm
  have hcoe : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin N => ℝ)
      (finProdFinEquiv (m := N) (n := N)).symm) =
      fun (f : Fin (N * N) → ℝ) (p : Fin N × Fin N) => f (finProdFinEquiv p) := by
    funext f p
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp
  have hre : reshape N = (MeasurableEquiv.curry (Fin N) (Fin N) ℝ) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : Fin N × Fin N => ℝ)
        (finProdFinEquiv (m := N) (n := N)).symm) ∘ WithLp.ofLp := by
    rw [hcoe]; rfl
  rw [hre, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
    (by fun_prop), map_ofLp_gauss, hmp.map_eq]
  have hc := Measure.infinitePi_map_curry (X := ℝ)
    (fun (_ : Fin N) (_ : Fin N) => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at hc
  exact hc

lemma law (N D : ℕ) : (gaussVec (N * N + D)).map (Psi N D) = (goe N).prod (gaussVec D) := by
  have hc : Psi N D ∘ concat2 (N * N) D = Prod.map (symOfRaw N ∘ reshape N) id := by
    funext p
    simp only [Function.comp_apply, Psi]
    congr 1
    · congr 1
      funext a b
      exact concat2_left _ _ p _
    · ext d
      exact concat2_right _ _ p d
  rw [← map_concat2, Measure.map_map (measurable_Psi N D) (measurable_concat2 _ _), hc,
    ← Measure.map_prod_map _ _ ((measurable_symOfRaw N).comp (by unfold reshape; fun_prop))
      measurable_id, Measure.map_id, ← Measure.map_map (measurable_symOfRaw N)
      (by unfold reshape; fun_prop), map_reshape]
  rfl


/-! ### New material -/

lemma measurable_blk {n : ℕ} (u v : Vec n) : Measurable (blk u v) := by
  unfold blk
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_const.mul (measurable_entry n i j)).mul measurable_const

lemma measurable_Tmap {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) :
    Measurable (Tmap f e) := by
  unfold Tmap
  refine Measurable.prodMk ?_ ?_
  · exact measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => measurable_blk _ _
  · have : Measurable (fun G : Mat n => fun d : Fin (N * r) =>
        blk (e (finProdFinEquiv.symm d).2) (f (finProdFinEquiv.symm d).1) G) :=
      measurable_pi_lambda _ fun d => measurable_blk _ _
    exact (WithLp.measurable_toLp 2 _).comp this

lemma measurable_coords {n N : ℕ} (f : Fin N → Vec n) : Measurable (coords f) := by
  unfold coords; fun_prop

lemma inner_eq_sum {n : ℕ} (x y : Vec n) : ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

lemma sum_finProd {a b : ℕ} (F : Fin (a * b) → ℝ) :
    ∑ k, F k = ∑ i, ∑ j, F (finProdFinEquiv (i, j)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]

lemma charFun_map_gauss {p m : ℕ} (A : Vec p → Vec m) (hA : Measurable A) (t : Vec m)
    (u : Vec p) (h : ∀ x, ⟪A x, t⟫ = ⟪x, u⟫) :
    charFun ((gaussVec p).map A) t = charFun (gaussVec p) u := by
  rw [charFun_apply, integral_map hA.aemeasurable (by fun_prop), charFun_apply]
  simp_rw [h]

lemma charFun_gauss_congr {p q : ℕ} (u : Vec p) (u' : Vec q) (h : ‖u‖ ^ 2 = ‖u'‖ ^ 2) :
    charFun (gaussVec p) u = charFun (gaussVec q) u' := by
  rw [charFun_gaussVec, charFun_gaussVec]
  have h' : ((‖u‖ : ℝ) : ℂ) ^ 2 = ((‖u'‖ : ℝ) : ℂ) ^ 2 := by exact_mod_cast h
  rw [h']

lemma map_coords {n N : ℕ} (f : Fin N → Vec n) (hf : Orthonormal ℝ f) :
    (gaussVec n).map (coords f) = gaussVec N := by
  have : IsProbabilityMeasure ((gaussVec n).map (coords f)) :=
    Measure.isProbabilityMeasure_map (measurable_coords f).aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_gauss _ (measurable_coords f) t (∑ a, t a • f a)]
  · apply charFun_gauss_congr
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    simp_rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.1 hf]
    simp [sq]
  · intro z
    rw [inner_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [coords, real_inner_smul_right, real_inner_comm]

/-! ### The symmetrization kernel -/

/-- The kernel `K(H)` with `∑ H ∘ symOfRaw g = ∑ g K(H)`. -/
noncomputable def Kf {k : ℕ} (H : Fin k → Fin k → ℝ) (i j : Fin k) : ℝ :=
  if i = j then Real.sqrt 2 * H i i else if i < j then H i j + H j i else 0

lemma symPair {k : ℕ} (H g : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, symOfRaw k g i j * H i j = ∑ i, ∑ j, g i j * Kf H i j := by
  have h1 : ∀ i j, symOfRaw k g i j * H i j =
      (if i = j then Real.sqrt 2 * H i i * g i i else 0) +
        (if i < j then H i j * g i j else 0) + (if j < i then H i j * g j i else 0) := by
    intro i j; unfold symOfRaw
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]; ring
    · subst h; simp; ring
    · simp [h, h.ne', not_lt.2 h.le]; ring
  have h2 : ∀ i j, g i j * Kf H i j =
      (if i = j then Real.sqrt 2 * H i i * g i i else 0) +
        (if i < j then H i j * g i j else 0) + (if i < j then H j i * g i j else 0) := by
    intro i j; unfold Kf
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne]; ring
    · subst h; simp; ring
    · simp [h.ne', not_lt.2 h.le]
  simp_rw [h1, h2, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma sum_Kf_sq {k : ℕ} (H : Fin k → Fin k → ℝ) :
    ∑ i, ∑ j, Kf H i j ^ 2 = (1 / 2) * ∑ i, ∑ j, (H i j + H j i) ^ 2 := by
  have h1 : ∀ i j, Kf H i j ^ 2 = (if i = j then 2 * H i i ^ 2 else 0) +
      (if i < j then (H i j + H j i) ^ 2 else 0) := by
    intro i j; unfold Kf
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne]
    · subst h; simp [mul_pow, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
    · simp [h.ne', not_lt.2 h.le]
  have h2 : ∀ i j, (H i j + H j i) ^ 2 = (if i = j then 4 * H i i ^ 2 else 0) +
      (if i < j then (H i j + H j i) ^ 2 else 0) + (if j < i then (H j i + H i j) ^ 2 else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp; ring
    · simp [h, h.ne', not_lt.2 h.le]; ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j,
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_add_distrib]
  have e3 : ∑ i : Fin k, ∑ j : Fin k, (if j < i then (H j i + H i j) ^ 2 else 0 : ℝ) =
      ∑ i, ∑ j, (if i < j then (H i j + H j i) ^ 2 else 0) := Finset.sum_comm
  have e4 : ∑ i : Fin k, ∑ j : Fin k, (if i = j then 4 * H i i ^ 2 else 0 : ℝ) =
      2 * ∑ i, ∑ j, (if i = j then 2 * H i i ^ 2 else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [e3, e4]; ring

/-! ### Frobenius norms -/

lemma swap4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℝ) :
    ∑ i, ∑ j, ∑ a, ∑ b, F a b i j = ∑ a, ∑ b, ∑ i, ∑ j, F a b i j := by
  calc ∑ i, ∑ j, ∑ a, ∑ b, F a b i j = ∑ i, ∑ a, ∑ j, ∑ b, F a b i j :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, F a b i j := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, F a b i j :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ j, F a b i j := Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma frob {n : ℕ} {α : Type*} [Fintype α] (c : α → ℝ) (u v : α → Vec n) :
    ∑ i, ∑ j, (∑ a, c a * u a i * v a j) ^ 2 =
      ∑ a, ∑ b, c a * c b * (∑ i, u a i * u b i) * (∑ j, v a j * v b j) := by
  have h1 : ∀ i j, (∑ a, c a * u a i * v a j) ^ 2 =
      ∑ a, ∑ b, c a * c b * (u a i * u b i) * (v a j * v b j) := by
    intro i j
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp_rw [h1]
  rw [swap4 (fun a b i j => c a * c b * (u a i * u b i) * (v a j * v b j))]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma sum_delta2 {β γ δ : Type*} [Fintype β] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (π1 : β → γ) (π2 : β → δ) (hinj : ∀ x y, π1 x = π1 y → π2 x = π2 y → x = y) (g : β → ℝ) :
    ∑ x, ∑ y, g x * g y * (if π1 x = π1 y then (1 : ℝ) else 0) *
      (if π2 x = π2 y then (1 : ℝ) else 0) = ∑ x, g x ^ 2 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  have : ∀ y, g x * g y * (if π1 x = π1 y then (1 : ℝ) else 0) *
      (if π2 x = π2 y then (1 : ℝ) else 0) = if x = y then g x ^ 2 else 0 := by
    intro y
    by_cases hxy : x = y
    · subst hxy; simp; ring
    · have : ¬ (π1 x = π1 y ∧ π2 x = π2 y) := fun h => hxy (hinj x y h.1 h.2)
      rw [if_neg hxy]
      by_cases h1 : π1 x = π1 y
      · have h2 : ¬ π2 x = π2 y := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
  simp_rw [this]
  simp


lemma dot_ite {n N : ℕ} {f : Fin N → Vec n} (hf : Orthonormal ℝ f) (a b : Fin N) :
    ∑ i, f a i * f b i = if a = b then 1 else 0 := by
  rw [← inner_eq_sum]; exact orthonormal_iff_ite.1 hf a b

lemma dot_fe {n N r : ℕ} {f : Fin N → Vec n} {e : Fin r → Vec n}
    (hfe : ∀ a c, ⟪f a, e c⟫ = 0) (a : Fin N) (c : Fin r) : ∑ i, f a i * e c i = 0 := by
  rw [← inner_eq_sum]; exact hfe a c

lemma dot_ef {n N r : ℕ} {f : Fin N → Vec n} {e : Fin r → Vec n}
    (hfe : ∀ a c, ⟪f a, e c⟫ = 0) (a : Fin N) (c : Fin r) : ∑ i, e c i * f a i = 0 := by
  rw [← inner_eq_sum, real_inner_comm]; exact hfe a c

/-! ### Embedding of `Mat N × Vec M` -/

/-- Flatten `(G, g)`. -/
noncomputable def iota (N M : ℕ) (p : Mat N × Vec M) : Vec (N * N + M) :=
  WithLp.toLp 2 (Fin.append (fun k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (WithLp.ofLp p.2))

/-- Left inverse of `iota`. -/
def psi (N M : ℕ) (x : Vec (N * N + M)) : Mat N × Vec M := (rawOf x, vecOf x)

lemma measurable_iota (N M : ℕ) : Measurable (iota N M) := by
  have h1 : Measurable fun p : Mat N × Vec M => Fin.append
      (fun k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (WithLp.ofLp p.2) := by
    rw [measurable_pi_iff]
    intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact (measurable_entry N _ _).comp measurable_fst
    · simp only [Fin.append_right]; fun_prop
  exact (WithLp.measurable_toLp 2 _).comp h1

lemma measurable_psi (N M : ℕ) : Measurable (psi N M) :=
  (measurable_rawOf N M).prodMk (measurable_vecOf N M)

lemma psi_iota (N M : ℕ) : psi N M ∘ iota N M = id := by
  funext p
  refine Prod.ext ?_ ?_
  · funext a b
    show Fin.append (fun k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (WithLp.ofLp p.2) (Fin.castAdd M (finProdFinEquiv (a, b))) = p.1 a b
    rw [Fin.append_left, Equiv.symm_apply_apply]
  · ext d
    show Fin.append (fun k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (WithLp.ofLp p.2) (Fin.natAdd (N * N) d) = p.2 d
    rw [Fin.append_right]

lemma inner_iota (N M : ℕ) (p : Mat N × Vec M) (t : Vec (N * N + M)) :
    ⟪iota N M p, t⟫ = ∑ a, ∑ b, p.1 a b * t (rawI N M (a, b)) + ∑ d, p.2 d * t (vecI N M d) := by
  rw [inner_eq_sum, Fin.sum_univ_add, sum_finProd]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    show Fin.append (fun k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (WithLp.ofLp p.2) (Fin.castAdd M (finProdFinEquiv (a, b))) * _ = _
    rw [Fin.append_left, Equiv.symm_apply_apply]; rfl
  · refine Finset.sum_congr rfl fun d _ => ?_
    show Fin.append (fun k => p.1 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
      (WithLp.ofLp p.2) (Fin.natAdd (N * N) d) * _ = _
    rw [Fin.append_right]; rfl

lemma goe_eq_map (n : ℕ) : goe n = (gaussVec (n * n)).map (symOfRaw n ∘ reshape n) := by
  rw [← Measure.map_map (measurable_symOfRaw n) (by unfold reshape; fun_prop), map_reshape]; rfl

/-! ### The left pairing -/

/-- The matrix `H` with `⟪ι T S, t⟫ = ∑ S ∘ H`. -/
noncomputable def Hmat {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n)
    (t : Vec (N * N + N * r)) (i j : Fin n) : ℝ :=
  ∑ p : Fin N × Fin N, t (rawI N (N * r) p) * f p.1 i * f p.2 j +
    ∑ d : Fin (N * r), t (vecI N (N * r) d) * e (finProdFinEquiv.symm d).2 i *
      f (finProdFinEquiv.symm d).1 j

lemma sum_blk {n : ℕ} {α : Type*} [Fintype α] (c : α → ℝ) (u v : α → Vec n) (S : Mat n) :
    ∑ a, blk (u a) (v a) S * c a = ∑ i, ∑ j, S i j * (∑ a, c a * u a i * v a j) := by
  simp only [blk, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

lemma inner_Tmap {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) (S : Mat n)
    (t : Vec (N * N + N * r)) :
    ⟪iota N (N * r) (Tmap f e S), t⟫ = ∑ i, ∑ j, S i j * Hmat f e t i j := by
  rw [inner_iota]
  have h1 := sum_blk (fun p : Fin N × Fin N => t (rawI N (N * r) p)) (fun p => f p.1)
    (fun p => f p.2) S
  rw [Fintype.sum_prod_type] at h1
  have h2 := sum_blk (fun d : Fin (N * r) => t (vecI N (N * r) d))
    (fun d => e (finProdFinEquiv.symm d).2) (fun d => f (finProdFinEquiv.symm d).1) S
  have e1 : ∑ a, ∑ b, (Tmap f e S).1 a b * t (rawI N (N * r) (a, b)) = _ := h1
  have e2 : ∑ d, (Tmap f e S).2 d * t (vecI N (N * r) d) = _ := h2
  rw [e1, e2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Hmat]; ring

/-- Coefficients of `H + Hᵀ`. -/
noncomputable def cS {N r : ℕ} (t : Vec (N * N + N * r)) :
    (Fin N × Fin N) ⊕ (Fin (N * r) ⊕ Fin (N * r)) → ℝ :=
  Sum.elim (fun p => t (rawI N (N * r) p) + t (rawI N (N * r) p.swap))
    (Sum.elim (fun d => t (vecI N (N * r) d)) (fun d => t (vecI N (N * r) d)))

/-- Left vectors of `H + Hᵀ`. -/
noncomputable def uS {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) :
    (Fin N × Fin N) ⊕ (Fin (N * r) ⊕ Fin (N * r)) → Vec n :=
  Sum.elim (fun p => f p.1)
    (Sum.elim (fun d => e (finProdFinEquiv.symm d).2) (fun d => f (finProdFinEquiv.symm d).1))

/-- Right vectors of `H + Hᵀ`. -/
noncomputable def vS {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) :
    (Fin N × Fin N) ⊕ (Fin (N * r) ⊕ Fin (N * r)) → Vec n :=
  Sum.elim (fun p => f p.2)
    (Sum.elim (fun d => f (finProdFinEquiv.symm d).1) (fun d => e (finProdFinEquiv.symm d).2))

lemma Hsym {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) (t : Vec (N * N + N * r))
    (i j : Fin n) :
    Hmat f e t i j + Hmat f e t j i = ∑ α, cS t α * uS f e α i * vS f e α j := by
  simp only [Fintype.sum_sum_type, cS, uS, vS, Sum.elim_inl, Sum.elim_inr, Hmat]
  have hs : ∑ p : Fin N × Fin N, t (rawI N (N * r) p) * f p.1 j * f p.2 i =
      ∑ p : Fin N × Fin N, t (rawI N (N * r) p.swap) * f p.1 i * f p.2 j := by
    conv_lhs => rw [← (Equiv.prodComm (Fin N) (Fin N)).sum_comp]
    exact Finset.sum_congr rfl fun p _ => by simp; ring
  have hB : ∑ d : Fin (N * r), t (vecI N (N * r) d) * e (finProdFinEquiv.symm d).2 j *
      f (finProdFinEquiv.symm d).1 i = ∑ d : Fin (N * r), t (vecI N (N * r) d) *
      f (finProdFinEquiv.symm d).1 i * e (finProdFinEquiv.symm d).2 j :=
    Finset.sum_congr rfl fun d _ => by ring
  rw [hs, hB]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

lemma frob_H {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) (hf : Orthonormal ℝ f)
    (he : Orthonormal ℝ e) (hfe : ∀ a c, ⟪f a, e c⟫ = 0) (t : Vec (N * N + N * r)) :
    ∑ i, ∑ j, (Hmat f e t i j + Hmat f e t j i) ^ 2 =
      ∑ a, ∑ b, (t (rawI N (N * r) (a, b)) + t (rawI N (N * r) (b, a))) ^ 2 +
        2 * ∑ d, t (vecI N (N * r) d) ^ 2 := by
  simp_rw [Hsym]
  rw [frob]
  simp only [Fintype.sum_sum_type, cS, uS, vS, Sum.elim_inl, Sum.elim_inr, dot_ite hf,
    dot_ite he, dot_fe hfe, dot_ef hfe, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add]
  have hinj : ∀ x y : Fin (N * r), (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm y).2 →
      (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 → x = y := fun x y h1 h2 =>
    finProdFinEquiv.symm.injective (Prod.ext h2 h1)
  rw [sum_delta2 Prod.fst Prod.snd (fun x y h1 h2 => Prod.ext h1 h2),
    sum_delta2 (fun d : Fin (N * r) => (finProdFinEquiv.symm d).2)
      (fun d => (finProdFinEquiv.symm d).1) hinj,
    sum_delta2 (fun d : Fin (N * r) => (finProdFinEquiv.symm d).1)
      (fun d => (finProdFinEquiv.symm d).2) (fun x y h1 h2 => hinj x y h2 h1),
    Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk]
  ring


/-! ### The two dual vectors -/

/-- Dual vector of the left side. -/
noncomputable def u1 {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n)
    (t : Vec (N * N + N * r)) : Vec (n * n) :=
  WithLp.toLp 2 (fun k => Kf (Hmat f e t) (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)

/-- Dual vector of the right side. -/
noncomputable def u2 (N M : ℕ) (t : Vec (N * N + M)) : Vec (N * N + M) :=
  WithLp.toLp 2 (Fin.append
    (fun k => Kf (fun a b => t (rawI N M (a, b))) (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm k).2) (fun d => t (vecI N M d)))

lemma pair_left {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n)
    (t : Vec (N * N + N * r)) (x : Vec (n * n)) :
    ⟪(iota N (N * r) ∘ Tmap f e ∘ symOfRaw n ∘ reshape n) x, t⟫ = ⟪x, u1 f e t⟫ := by
  simp only [Function.comp_apply]
  rw [inner_Tmap, symPair, inner_eq_sum, sum_finProd]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show _ = x (finProdFinEquiv (i, j)) *
    Kf (Hmat f e t) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2
  rw [Equiv.symm_apply_apply]; rfl

lemma pair_right (N M : ℕ) (t x : Vec (N * N + M)) :
    ⟪(iota N M ∘ Psi N M) x, t⟫ = ⟪x, u2 N M t⟫ := by
  simp only [Function.comp_apply]
  rw [inner_iota, inner_eq_sum, Fin.sum_univ_add, sum_finProd]
  congr 1
  · have := symPair (fun a b => t (rawI N M (a, b))) (rawOf x)
    refine this.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    show _ = x (Fin.castAdd M (finProdFinEquiv (a, b))) * Fin.append
      (fun k => Kf (fun a b => t (rawI N M (a, b))) (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) (fun d => t (vecI N M d)) (Fin.castAdd M (finProdFinEquiv (a, b)))
    rw [Fin.append_left, Equiv.symm_apply_apply]; rfl
  · refine Finset.sum_congr rfl fun d _ => ?_
    show _ = x (Fin.natAdd (N * N) d) * Fin.append
      (fun k => Kf (fun a b => t (rawI N M (a, b))) (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) (fun d => t (vecI N M d)) (Fin.natAdd (N * N) d)
    rw [Fin.append_right]; rfl

lemma norm_u1 {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) (hf : Orthonormal ℝ f)
    (he : Orthonormal ℝ e) (hfe : ∀ a c, ⟪f a, e c⟫ = 0) (t : Vec (N * N + N * r)) :
    ‖u1 f e t‖ ^ 2 = (1 / 2) * ∑ a, ∑ b,
      (t (rawI N (N * r) (a, b)) + t (rawI N (N * r) (b, a))) ^ 2 +
        ∑ d, t (vecI N (N * r) d) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, sum_finProd]
  have : ∀ i j, (u1 f e t) (finProdFinEquiv (i, j)) = Kf (Hmat f e t) i j := by
    intro i j
    show Kf (Hmat f e t) (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 = _
    rw [Equiv.symm_apply_apply]
  simp_rw [this]
  rw [sum_Kf_sq, frob_H f e hf he hfe]
  ring

lemma norm_u2 (N M : ℕ) (t : Vec (N * N + M)) :
    ‖u2 N M t‖ ^ 2 = (1 / 2) * ∑ a, ∑ b, (t (rawI N M (a, b)) + t (rawI N M (b, a))) ^ 2 +
        ∑ d, t (vecI N M d) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_add, sum_finProd]
  have h1 : ∀ i j, (u2 N M t) (Fin.castAdd M (finProdFinEquiv (i, j))) =
      Kf (fun a b => t (rawI N M (a, b))) i j := by
    intro i j
    show Fin.append
      (fun k => Kf (fun a b => t (rawI N M (a, b))) (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) (fun d => t (vecI N M d))
        (Fin.castAdd M (finProdFinEquiv (i, j))) = _
    rw [Fin.append_left, Equiv.symm_apply_apply]
  have h2 : ∀ d, (u2 N M t) (Fin.natAdd (N * N) d) = t (vecI N M d) := by
    intro d
    show Fin.append
      (fun k => Kf (fun a b => t (rawI N M (a, b))) (finProdFinEquiv.symm k).1
        (finProdFinEquiv.symm k).2) (fun d => t (vecI N M d)) (Fin.natAdd (N * N) d) = _
    rw [Fin.append_right]
  simp_rw [h1, h2]
  rw [sum_Kf_sq]

lemma goe_block {n N r : ℕ} (f : Fin N → Vec n) (e : Fin r → Vec n) (hf : Orthonormal ℝ f)
    (he : Orthonormal ℝ e) (hfe : ∀ a c, ⟪f a, e c⟫ = 0) :
    (goe n).map (Tmap f e) = (goe N).prod (gaussVec (N * r)) := by
  have hι := measurable_iota N (N * r)
  have hψ := measurable_psi N (N * r)
  suffices h : ((goe n).map (Tmap f e)).map (iota N (N * r)) =
      ((goe N).prod (gaussVec (N * r))).map (iota N (N * r)) by
    have := congrArg (fun μ => μ.map (psi N (N * r))) h
    simp only [Measure.map_map hψ hι, psi_iota, Measure.map_id] at this
    exact this
  have hR : Measurable (symOfRaw n ∘ reshape n) :=
    (measurable_symOfRaw n).comp (by unfold reshape; fun_prop)
  have hA1 : Measurable (iota N (N * r) ∘ Tmap f e ∘ symOfRaw n ∘ reshape n) :=
    hι.comp ((measurable_Tmap f e).comp hR)
  have hA2 : Measurable (iota N (N * r) ∘ Psi N (N * r)) := hι.comp (measurable_Psi N _)
  rw [goe_eq_map, Measure.map_map (measurable_Tmap f e) hR, Measure.map_map hι
    ((measurable_Tmap f e).comp hR), ← law, Measure.map_map hι (measurable_Psi N _)]
  have : IsProbabilityMeasure ((gaussVec (n * n)).map
      (iota N (N * r) ∘ Tmap f e ∘ symOfRaw n ∘ reshape n)) :=
    Measure.isProbabilityMeasure_map hA1.aemeasurable
  have : IsProbabilityMeasure ((gaussVec (N * N + N * r)).map
      (iota N (N * r) ∘ Psi N (N * r))) :=
    Measure.isProbabilityMeasure_map hA2.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_gauss _ hA1 t (u1 f e t) (fun x => pair_left f e t x),
    charFun_map_gauss _ hA2 t (u2 N (N * r) t) (fun x => pair_right N (N * r) t x)]
  apply charFun_gauss_congr
  rw [norm_u1 f e hf he hfe, norm_u2]


/-! ## Main reduction -/

/-! ### Basic instances and measurability -/

lemma measurable_symOfRaw' (N : ℕ) : Measurable (symOfRaw N) := by
  refine measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  unfold symOfRaw
  split_ifs <;> fun_prop

instance instProbGoe' (N : ℕ) : IsProbabilityMeasure (goe N) := by
  unfold goe; exact Measure.isProbabilityMeasure_map (measurable_symOfRaw' N).aemeasurable

instance instProbGauss' (n : ℕ) : IsProbabilityMeasure (gaussVec n) := by
  unfold gaussVec; infer_instance

instance instGaussGauss' (n : ℕ) : IsGaussian (gaussVec n) := by
  unfold gaussVec; infer_instance

lemma measurable_entry' (N : ℕ) (a b : Fin N) : Measurable (fun G : Mat N => G a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

/-! ### All moments -/

section AllLp
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All finite moments. -/
def AllLp (P : Measure Ω) (f : Ω → ℂ) : Prop := ∀ p : ℝ≥0∞, p ≠ ∞ → MemLp f p P

lemma holder_two (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p := by
  constructor
  rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
    ENNReal.inv_two_add_inv_two, one_mul]

lemma AllLp.mul {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x * g x) := by
  intro p hp
  have h2 : (2 * p) ≠ ∞ := ENNReal.mul_ne_top (by simp) hp
  have := holder_two p
  exact (hg (2 * p) h2).mul' (hf (2 * p) h2)

lemma AllLp.add {f g : Ω → ℂ} (hf : AllLp P f) (hg : AllLp P g) :
    AllLp P (fun x => f x + g x) := fun p hp => (hf p hp).add (hg p hp)

lemma AllLp.const_mul {f : Ω → ℂ} (hf : AllLp P f) (c : ℂ) :
    AllLp P (fun x => c * f x) := fun p hp => (hf p hp).const_mul c

lemma AllLp.const [IsFiniteMeasure P] (c : ℂ) : AllLp P (fun _ => c) :=
  fun _ _ => memLp_const c

lemma AllLp.prod [IsFiniteMeasure P] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AllLp.const (P := P) 1
  | insert a s has ih =>
    simp_rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma AllLp.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℂ}
    (hf : ∀ i ∈ s, AllLp P (f i)) : AllLp P (fun x => ∑ i ∈ s, f i x) :=
  fun p hp => memLp_finsetSum s (fun i hi => hf i hi p hp)

lemma AllLp.integrable {f : Ω → ℂ} (hf : AllLp P f) : Integrable f P :=
  memLp_one_iff_integrable.1 (hf 1 ENNReal.one_ne_top)

lemma AllLp.comp_mp {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {g : Ω' → Ω}
    {f : Ω → ℂ} (hf : AllLp P f) (hg : MeasurePreserving g Q P) : AllLp Q (f ∘ g) :=
  fun p hp => (hf p hp).comp_measurePreserving hg

end AllLp

lemma allLp_coord (n : ℕ) (κ : Fin n) : AllLp (gaussVec n) (fun v => ((v κ : ℝ) : ℂ)) := by
  intro p hp
  have := IsGaussian.memLp_dual (gaussVec n) (EuclideanSpace.proj κ) p hp
  exact this.ofReal

lemma allLp_raw (N : ℕ) (a b : Fin N) :
    AllLp (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (fun g => ((g a b : ℝ) : ℂ)) := by
  intro p hp
  have h1 : MeasurePreserving (fun g : Fin N → Fin N → ℝ => g a)
      (Measure.pi fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin N => Measure.pi fun _ : Fin N => gaussianReal 0 1) a
  have h2 : MeasurePreserving (fun g : Fin N → ℝ => g b)
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) b
  have hid : MemLp (id : ℝ → ℝ) p (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) p.toNNReal
    rwa [ENNReal.coe_toNNReal hp] at this
  exact ((hid.comp_measurePreserving h2).comp_measurePreserving h1).ofReal

lemma allLp_goe (N : ℕ) (a b : Fin N) : AllLp (goe N) (fun G => ((G a b : ℝ) : ℂ)) := by
  intro p hp
  unfold goe
  rw [memLp_map_measure_iff (by
      exact (Complex.measurable_ofReal.comp (measurable_entry' N a b)).aestronglyMeasurable)
    (measurable_symOfRaw' N).aemeasurable]
  by_cases h1 : a = b
  · have e : (fun G : Mat N => ((G a b : ℝ) : ℂ)) ∘ symOfRaw N =
        fun g => ((Real.sqrt 2 : ℝ) : ℂ) * ((g b b : ℝ) : ℂ) := by
      funext g; subst h1; simp [symOfRaw]
    rw [e]; exact (allLp_raw N b b).const_mul _ p hp
  · by_cases h2 : a < b
    · have e : (fun G : Mat N => ((G a b : ℝ) : ℂ)) ∘ symOfRaw N =
          fun g => ((g a b : ℝ) : ℂ) := by
        funext g; simp [symOfRaw, h1, h2]
      rw [e]; exact allLp_raw N a b p hp
    · have e : (fun G : Mat N => ((G a b : ℝ) : ℂ)) ∘ symOfRaw N =
          fun g => ((g b a : ℝ) : ℂ) := by
        funext g; simp [symOfRaw, h1, h2]
      rw [e]; exact allLp_raw N b a p hp


/-! ### Copied combinatorics -/

lemma measurable_herm (n j : ℕ) (k : Fin j → Fin n) :
    Measurable (fun x : Vec n => hermiteTensor n j x k) := by
  unfold hermiteTensor
  have hc : Continuous (fun p : Vec n × Vec n =>
      ∏ t, ((p.1 (k t) : ℂ) + I * (p.2 (k t) : ℂ))) := by
    refine continuous_finsetProd _ fun t _ => ?_
    have h1 : Continuous fun p : Vec n × Vec n => p.1 (k t) :=
      (PiLp.continuous_apply 2 _ (k t)).comp continuous_fst
    have h2 : Continuous fun p : Vec n × Vec n => p.2 (k t) :=
      (PiLp.continuous_apply 2 _ (k t)).comp continuous_snd
    exact (continuous_ofReal.comp h1).add (continuous_const.mul (continuous_ofReal.comp h2))
  exact (hc.stronglyMeasurable.integral_prod_right' (ν := gaussVec n)).measurable

lemma measurable_goeHT (N m : ℕ) (e : Fin m → Fin N × Fin N) :
    Measurable (fun G : Mat N => goeHermiteTensor N m G e) := by
  unfold goeHermiteTensor
  have hm : Measurable (fun p : Mat N × Mat N =>
      ∏ t, ((p.1 (e t).1 (e t).2 : ℂ) + I * (p.2 (e t).1 (e t).2 : ℂ))) := by
    refine Finset.measurable_prod _ fun t _ => ?_
    have h1 : Measurable fun p : Mat N × Mat N => p.1 (e t).1 (e t).2 :=
      (measurable_entry' N _ _).comp measurable_fst
    have h2 : Measurable fun p : Mat N × Mat N => p.2 (e t).1 (e t).2 :=
      (measurable_entry' N _ _).comp measurable_snd
    exact (Complex.measurable_ofReal.comp h1).add
      (measurable_const.mul (Complex.measurable_ofReal.comp h2))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := goe N)).measurable

lemma measurable_mixedChaos {N D : ℕ} (φ : Vec N → ℝ)
    (L : EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin N)) (m c : ℕ) :
    Measurable (fun p : Mat N × Vec D => mixedChaos φ L m c p.1 p.2) := by
  unfold mixedChaos Jsym linPowHermite
  refine Finset.measurable_sum _ fun i _ => ?_
  refine (measurable_const.mul ?_).mul ?_
  · refine measurable_const.mul (Finset.measurable_sum _ fun σ _ => ?_)
    exact (measurable_goeHT N m _).comp measurable_fst
  · refine Finset.measurable_sum _ fun a _ => measurable_const.mul ?_
    exact (measurable_herm D c a).comp measurable_snd

lemma wick_perm (N r : ℕ) (φ : Vec N → ℝ) (τ : Equiv.Perm (Fin r)) (i : Fin r → Fin N) :
    wick N r φ (i ∘ τ) = wick N r φ i := by
  unfold wick
  congr 1
  funext q
  exact Equiv.prod_comp τ (fun j => ((q.1 (i j) : ℂ) + I * (q.2 (i j) : ℂ)))

/-- Extend a permutation of the first `2m` slots by the identity. -/
def extPerm (m c : ℕ) (σ : Equiv.Perm (Fin (2 * m))) : Equiv.Perm (Fin (2 * m + c)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ (Equiv.refl (Fin c))).trans finSumFinEquiv)

lemma extPerm_castAdd (m c : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (t : Fin (2 * m)) :
    extPerm m c σ (Fin.castAdd c t) = Fin.castAdd c (σ t) := by
  simp [extPerm]

lemma extPerm_natAdd (m c : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (t : Fin c) :
    extPerm m c σ (Fin.natAdd (2 * m) t) = Fin.natAdd (2 * m) t := by
  simp [extPerm]

lemma drop_Jsym {N m c : ℕ} (W : (Fin (2 * m + c) → Fin N) → ℂ)
    (hW : ∀ (τ : Equiv.Perm (Fin (2 * m + c))) i, W (i ∘ τ) = W i)
    (T : (Fin m → Fin N × Fin N) → ℂ) (V : (Fin c → Fin N) → ℂ) :
    ∑ i : Fin (2 * m + c) → Fin N, W i * Jsym N m T (fun t => i (Fin.castAdd c t)) *
        V (fun t => i (Fin.natAdd (2 * m) t)) =
      ∑ i : Fin (2 * m + c) → Fin N, W i * T (pairIdx (fun t => i (Fin.castAdd c t))) *
        V (fun t => i (Fin.natAdd (2 * m) t)) := by
  have key : ∀ σ : Equiv.Perm (Fin (2 * m)),
      ∑ i : Fin (2 * m + c) → Fin N, W i * T (pairIdx ((fun t => i (Fin.castAdd c t)) ∘ σ)) *
        V (fun t => i (Fin.natAdd (2 * m) t)) =
      ∑ i : Fin (2 * m + c) → Fin N, W i * T (pairIdx (fun t => i (Fin.castAdd c t))) *
        V (fun t => i (Fin.natAdd (2 * m) t)) := by
    intro σ
    set τ := extPerm m c σ
    rw [← Equiv.sum_comp (Equiv.arrowCongr τ (Equiv.refl (Fin N)))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : ∀ t, (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) (Fin.castAdd c (σ t)) =
        i (Fin.castAdd c t) := by
      intro t
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 1
      rw [Equiv.symm_apply_eq]
      exact (extPerm_castAdd m c σ t).symm
    have e2 : ∀ t, (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) (Fin.natAdd (2 * m) t) =
        i (Fin.natAdd (2 * m) t) := by
      intro t
      simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq]
      congr 1
      rw [Equiv.symm_apply_eq]
      exact (extPerm_natAdd m c σ t).symm
    have e3 : W (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) = W i := by
      have : (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) = i ∘ τ.symm := by
        funext b; simp [Equiv.arrowCongr_apply]
      rw [this, hW]
    have e1' : ((fun t => (Equiv.arrowCongr τ (Equiv.refl (Fin N)) i) (Fin.castAdd c t)) ∘ σ) =
        fun t => i (Fin.castAdd c t) := funext fun t => e1 t
    simp only [e2, e3]
    rw [e1']
  unfold Jsym
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have key' : ∀ σ : Equiv.Perm (Fin (2 * m)),
      ∑ i : Fin (2 * m + c) → Fin N, W i * ((((2 * m).factorial : ℕ) : ℂ)⁻¹ *
        T (pairIdx ((fun t => i (Fin.castAdd c t)) ∘ σ))) * V (fun t => i (Fin.natAdd (2 * m) t)) =
      (((2 * m).factorial : ℕ) : ℂ)⁻¹ * ∑ i : Fin (2 * m + c) → Fin N, W i *
        T (pairIdx (fun t => i (Fin.castAdd c t))) * V (fun t => i (Fin.natAdd (2 * m) t)) := by
    intro σ
    rw [← key σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key']
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (Nat.factorial_pos _).ne'), one_mul]

/-- `(j, b) ↦ 2j + b`. -/
def finPairEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
  left_inv p := by ext <;> simp <;> omega
  right_inv m := by ext; simp; omega

lemma prod_fin_two_mul {M : Type*} [CommMonoid M] (k : ℕ) (g : Fin (2 * k) → M) :
    ∏ m, g m = ∏ j : Fin k, g ⟨2 * j.1, by omega⟩ * g ⟨2 * j.1 + 1, by omega⟩ := by
  rw [← (finPairEquiv k).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Fin.prod_univ_two]
  rfl

/-- Multi-indices of order `2k` as `k` pairs. -/
def pairEquiv (n k : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun := pairIdx
  invFun f m := if m.1 % 2 = 0 then (f ⟨m.1 / 2, by omega⟩).1 else (f ⟨m.1 / 2, by omega⟩).2
  left_inv i := by
    funext m
    simp only [pairIdx]
    split_ifs with h
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega
  right_inv f := by
    funext j
    have h1 : (2 * j.1) % 2 = 0 := by omega
    have h2 : ¬ (2 * j.1 + 1) % 2 = 0 := by omega
    have e1 : (⟨2 * j.1 / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp)
    have e2 : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j := Fin.ext (by simp; omega)
    simp only [pairIdx, h1, h2, if_true, if_false, e1, e2]

lemma bilin_pow (n k : ℕ) (w : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ) :
    bilin M w w ^ k = ∑ i : Fin (2 * k) → Fin n,
      (∏ m, w (i m)) * ∏ j, M (pairIdx i j).1 (pairIdx i j).2 := by
  have h1 : bilin M w w = ∑ p : Fin n × Fin n, w p.1 * M p.1 p.2 * w p.2 := by
    rw [bilin, Fintype.sum_prod_type]
  rw [h1, ← Fin.prod_const, Fintype.prod_sum]
  rw [← (pairEquiv n k).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [prod_fin_two_mul, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [pairEquiv, Equiv.coe_fn_mk, pairIdx]
  ring

/-! ### The reduced bulk moment -/

section Reduced
variable {N M : ℕ}

/-- `w = y + i z`. -/
noncomputable def wc (y z : Vec N) (a : Fin N) : ℂ := (y a : ℂ) + I * (z a : ℂ)

/-- `(L (D + i D'))_a`. -/
noncomputable def Bvec (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (D D' : Vec M) (a : Fin N) : ℂ :=
  ∑ d, linEntry L a d * ((D d : ℂ) + I * (D' d : ℂ))

/-- The quadratic part `w^T (G + i G') w`. -/
noncomputable def quadR (G : Mat N) (q : (Vec N × Vec N) × (Mat N × Vec M)) : ℂ :=
  bilin (cMat G q.2.1) (wc q.1.1 q.1.2) (wc q.1.1 q.1.2)

/-- The linear part `⟨L(D + i D'), w⟩`. -/
noncomputable def linR (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (D : Vec M)
    (q : (Vec N × Vec N) × (Mat N × Vec M)) : ℂ :=
  ∑ a, wc q.1.1 q.1.2 a * Bvec L D q.2.2 a

lemma pow_expand (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (G : Mat N)
    (D : Vec M) (m c : ℕ) (q : (Vec N × Vec N) × (Mat N × Vec M)) :
    quadR G q ^ m * linR L D q ^ c = ∑ idx : Fin (2 * m + c) → Fin N,
      (∏ u, wc q.1.1 q.1.2 (idx u)) *
        ((∏ t, cMat G q.2.1 (pairIdx (fun t => idx (Fin.castAdd c t)) t).1
            (pairIdx (fun t => idx (Fin.castAdd c t)) t).2) *
          ∏ s, Bvec L D q.2.2 (idx (Fin.natAdd (2 * m) s))) := by
  unfold quadR linR
  rw [bilin_pow, ← Fin.prod_const c, Fintype.prod_sum, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type', ← (Fin.appendEquiv (2 * m) c).sum_comp]
  refine Fintype.sum_congr _ _ fun p => ?_
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left, Fin.append_right,
    Fin.prod_univ_add, Finset.prod_mul_distrib]
  ring

lemma allLp_wcoord {μ : Measure (Vec N)} [IsProbabilityMeasure μ]
    (hY : ∀ a, AllLp μ (fun y => ((y a : ℝ) : ℂ))) (idx : Fin M → Fin N) :
    AllLp (μ.prod (gaussVec N)) (fun q => ∏ u, wc q.1 q.2 (idx u)) := by
  refine AllLp.prod _ fun u _ => ?_
  have h1 : AllLp (μ.prod (gaussVec N)) (fun q => ((q.1 (idx u) : ℝ) : ℂ)) :=
    (hY (idx u)).comp_mp (measurePreserving_fst (μ := μ) (ν := gaussVec N))
  have h2 : AllLp (μ.prod (gaussVec N)) (fun q => ((q.2 (idx u) : ℝ) : ℂ)) :=
    (allLp_coord N (idx u)).comp_mp (measurePreserving_snd (μ := μ) (ν := gaussVec N))
  exact h1.add (h2.const_mul I)

lemma allLp_Yprod (G : Mat N) (m : ℕ) (e : Fin m → Fin N × Fin N) :
    AllLp (goe N) (fun G' => ∏ t, cMat G G' (e t).1 (e t).2) := by
  refine AllLp.prod _ fun t _ => ?_
  exact (AllLp.const _).add ((allLp_goe N _ _).const_mul I)

lemma allLp_Bvec (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (D : Vec M)
    (c : ℕ) (i : Fin c → Fin N) :
    AllLp (gaussVec M) (fun z => ∏ s, Bvec L D z (i s)) := by
  refine AllLp.prod _ fun s _ => ?_
  refine AllLp.sum _ fun d _ => ?_
  exact ((AllLp.const _).add ((allLp_coord M d).const_mul I)).const_mul _

lemma allLp_herm (D : Vec M) (c : ℕ) (a : Fin c → Fin M) :
    AllLp (gaussVec M) (fun z => ∏ s, ((D (a s) : ℂ) + I * (z (a s) : ℂ))) :=
  AllLp.prod _ fun s _ => (AllLp.const _).add ((allLp_coord M (a s)).const_mul I)

lemma integral_Bprod (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (D : Vec M)
    (c : ℕ) (i : Fin c → Fin N) :
    ∫ z, ∏ s, Bvec L D z (i s) ∂(gaussVec M) = linPowHermite L c D i := by
  unfold Bvec linPowHermite hermiteTensor
  simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [integral_finsetSum _ fun a _ => ((allLp_herm D c a).const_mul _).integrable]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul]

lemma integral_term {μ : Measure (Vec N)} [IsProbabilityMeasure μ]
    (φ : Vec N → ℝ) (hμ : μ = (gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x)))
    (hY : ∀ a, AllLp μ (fun y => ((y a : ℝ) : ℂ)))
    (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (G : Mat N) (D : Vec M)
    (m c : ℕ) :
    ∫ q, quadR G q ^ m * linR L D q ^ c ∂((bulkPair N φ).prod ((goe N).prod (gaussVec M))) =
      mixedChaos φ L m c G D := by
  have hbp : bulkPair N φ = μ.prod (gaussVec N) := by rw [bulkPair, hμ]
  have : IsProbabilityMeasure (bulkPair N φ) := by rw [hbp]; infer_instance
  simp_rw [pow_expand]
  rw [integral_finsetSum _ fun idx _ => ?_]
  · unfold mixedChaos
    rw [drop_Jsym (wick N (2 * m + c) φ) (wick_perm N (2 * m + c) φ)]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [integral_prod_mul (fun q : Vec N × Vec N => ∏ u, wc q.1 q.2 (idx u))
      (fun r : Mat N × Vec M =>
        (∏ t, cMat G r.1 (pairIdx (fun t => idx (Fin.castAdd c t)) t).1
            (pairIdx (fun t => idx (Fin.castAdd c t)) t).2) *
          ∏ s, Bvec L D r.2 (idx (Fin.natAdd (2 * m) s)))]
    rw [integral_prod_mul (fun G' : Mat N => ∏ t, cMat G G'
        (pairIdx (fun t => idx (Fin.castAdd c t)) t).1
            (pairIdx (fun t => idx (Fin.castAdd c t)) t).2)
      (fun z : Vec M => ∏ s, Bvec L D z (idx (Fin.natAdd (2 * m) s))), integral_Bprod,
      ← mul_assoc]
    rfl
  · rw [hbp]
    exact (allLp_wcoord hY idx).integrable.mul_prod
      ((allLp_Yprod G m _).integrable.mul_prod (allLp_Bvec L D c _).integrable)

/-- The reduced bulk part `½ w^T (G + iG') w + ⟨L(D + iD'), w⟩`. -/
noncomputable def PhiR (G : Mat N) (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (D : Vec M) (q : (Vec N × Vec N) × (Mat N × Vec M)) : ℂ :=
  quadR G q / 2 + linR L D q

lemma integrable_term {μ : Measure (Vec N)} [IsProbabilityMeasure μ]
    (φ : Vec N → ℝ) (hμ : μ = (gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x)))
    (hY : ∀ a, AllLp μ (fun y => ((y a : ℝ) : ℂ)))
    (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (G : Mat N) (D : Vec M)
    (m c : ℕ) :
    Integrable (fun q => quadR G q ^ m * linR L D q ^ c)
      ((bulkPair N φ).prod ((goe N).prod (gaussVec M))) := by
  have hbp : bulkPair N φ = μ.prod (gaussVec N) := by rw [bulkPair, hμ]
  simp_rw [pow_expand]
  refine integrable_finsetSum _ fun idx _ => ?_
  rw [hbp]
  exact (allLp_wcoord hY idx).integrable.mul_prod
    ((allLp_Yprod G m _).integrable.mul_prod (allLp_Bvec L D c _).integrable)

lemma reduced_moment {μ : Measure (Vec N)} [IsProbabilityMeasure μ]
    (φ : Vec N → ℝ) (hμ : μ = (gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x)))
    (hY : ∀ a, AllLp μ (fun y => ((y a : ℝ) : ℂ)))
    (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (G : Mat N) (D : Vec M)
    (j : ℕ) :
    ∫ q, PhiR G L D q ^ j ∂((bulkPair N φ).prod ((goe N).prod (gaussVec M))) =
      ∑ c ∈ Finset.range (j + 1), ((j.choose c : ℂ) * (1 / 2 : ℂ) ^ (j - c)) *
        mixedChaos φ L (j - c) c G D := by
  have e : ∀ q, PhiR G L D q ^ j = ∑ c ∈ Finset.range (j + 1),
      ((j.choose c : ℂ) * (1 / 2 : ℂ) ^ (j - c)) * (quadR G q ^ (j - c) * linR L D q ^ c) := by
    intro q
    rw [PhiR, add_comm, add_pow]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [div_pow, one_div, inv_pow]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun c _ =>
    (integrable_term φ hμ hY L G D (j - c) c).const_mul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_const_mul, integral_term φ hμ hY]

end Reduced

/-! ### Linear-algebra transport -/

/-- The embedding `y ↦ ∑ y_a f_a`. -/
noncomputable def emb {n N : ℕ} (f : Fin N → Vec n) (y : Vec N) : Vec n := ∑ a, y a • f a

lemma measurable_emb {n N : ℕ} (f : Fin N → Vec n) : Measurable (emb f) := by
  unfold emb; fun_prop

/-- The map `X ↦ X v` from `ℂ^{N × r}` (flattened) to `ℂ^N`. -/
noncomputable def LmatL {N r : ℕ} (v : Fin r → ℂ) :
    EuclideanSpace ℂ (Fin (N * r)) →ₗ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun X := WithLp.toLp 2 (fun a => ∑ c, X (finProdFinEquiv (a, c)) * v c)
  map_add' X Y := by
    ext a; simp [add_mul, Finset.sum_add_distrib]
  map_smul' z X := by
    ext a; simp [Finset.mul_sum, mul_assoc]

noncomputable def Lmat {N r : ℕ} (v : Fin r → ℂ) :
    EuclideanSpace ℂ (Fin (N * r)) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap (LmatL v)

lemma Lmat_apply {N r : ℕ} (v : Fin r → ℂ) (X : EuclideanSpace ℂ (Fin (N * r))) (a : Fin N) :
    Lmat v X a = ∑ c, X (finProdFinEquiv (a, c)) * v c := rfl

lemma sum_linEntry_Lmat {N r : ℕ} (v : Fin r → ℂ) (a : Fin N) (x : Fin (N * r) → ℂ) :
    ∑ d, linEntry (Lmat v) a d * x d = ∑ c, v c * x (finProdFinEquiv (a, c)) := by
  unfold linEntry
  simp only [Lmat_apply, PiLp.single_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [ite_mul, eq_comm]

lemma norm_Lmat_le {N r : ℕ} (v : Fin r → ℂ) :
    ‖(Lmat v : EuclideanSpace ℂ (Fin (N * r)) →L[ℂ] EuclideanSpace ℂ (Fin N))‖ ≤
      Real.sqrt (∑ c, ‖v c‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun X => ?_
  set S := ∑ c, ‖v c‖ ^ 2
  have hX : ‖X‖ ^ 2 = ∑ a : Fin N, ∑ c : Fin r, ‖X (finProdFinEquiv (a, c))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  have hLX : ‖Lmat v X‖ ^ 2 ≤ S * ‖X‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hX, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Lmat_apply]
    calc ‖∑ c, X (finProdFinEquiv (a, c)) * v c‖ ^ 2
        ≤ (∑ c, ‖X (finProdFinEquiv (a, c))‖ * ‖v c‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ (∑ c, ‖X (finProdFinEquiv (a, c))‖ ^ 2) * ∑ c, ‖v c‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = S * ∑ c, ‖X (finProdFinEquiv (a, c))‖ ^ 2 := by ring
  calc ‖Lmat v X‖ = Real.sqrt (‖Lmat v X‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (S * ‖X‖ ^ 2) := Real.sqrt_le_sqrt hLX
    _ = Real.sqrt S * ‖X‖ := by
      rw [Real.sqrt_mul (Finset.sum_nonneg fun c _ => by positivity), Real.sqrt_sq (norm_nonneg _)]

lemma bilin_cMat_real {n : ℕ} (u w : Vec n) (G G' : Mat n) :
    bilin (cMat G G') (fun i => (u i : ℂ)) (fun j => (w j : ℂ)) =
      (blk u w G : ℂ) + I * (blk u w G' : ℂ) := by
  unfold bilin cMat blk
  push_cast
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma bilin_sum {n p q : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin p → ℂ) (u : Fin p → Vec n)
    (y : Fin q → ℂ) (w : Fin q → Vec n) :
    bilin M (fun i => ∑ α, x α * (u α i : ℂ)) (fun j => ∑ β, y β * (w β j : ℂ)) =
      ∑ α, ∑ β, x α * y β * bilin M (fun i => (u α i : ℂ)) (fun j => (w β j : ℂ)) := by
  unfold bilin
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, i, 2, j]; rw [Finset.sum_comm]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, α, 2, i]; rw [Finset.sum_comm]
  conv_lhs => enter [2, α]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma emb_apply {n N : ℕ} (f : Fin N → Vec n) (y : Vec N) (i : Fin n) :
    emb f y i = ∑ a, y a * f a i := by
  simp [emb]

lemma cplx_emb {n N : ℕ} (f : Fin N → Vec n) (y z : Vec N) :
    cplx (emb f y) (emb f z) = fun i => ∑ a, wc y z a * (f a i : ℂ) := by
  funext i
  simp only [cplx, emb_apply, wc]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma bulkV_eq {n N r : ℕ} (W : Submodule ℝ (Vec n)) (f : Fin N → Vec n) (e : Fin r → Vec n)
    (y : Vec N) (Z : Vec n) (G G' : Mat n) (ya yb : Vec r)
    (hP : W.starProjection Z = emb f (coords f Z)) :
    bulkV W (cplx (emb e ya) (emb e yb)) (emb f y) Z G G' =
      PhiR (Tmap f e G).1 (Lmat (N := N) (wc ya yb)) (Tmap f e G).2
        ((y, coords f Z), Tmap f e G') := by
  unfold bulkV PhiR quadR linR
  rw [hP, cplx_emb, cplx_emb, bilin_sum, bilin_sum]
  simp only [bilin_cMat_real]
  congr 1
  · congr 1
    unfold bilin cMat Tmap
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    ring
  · unfold Bvec
    simp only [sum_linEntry_Lmat, Tmap, Equiv.symm_apply_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

lemma measurable_PhiR_pow {N M : ℕ} (G : Mat N)
    (L : EuclideanSpace ℂ (Fin M) →L[ℂ] EuclideanSpace ℂ (Fin N)) (D : Vec M) (j : ℕ) :
    Measurable (fun q : Vec N × (Vec N × (Mat N × Vec M)) =>
      PhiR G L D ((q.1, q.2.1), q.2.2) ^ j) := by
  unfold PhiR quadR linR bilin cMat wc Bvec
  fun_prop

lemma transport_moment {n N r : ℕ} (W : Submodule ℝ (Vec n)) (f : Fin N → Vec n)
    (e : Fin r → Vec n) (hf : Orthonormal ℝ f) (he : Orthonormal ℝ e)
    (hfe : ∀ a c, ⟪f a, e c⟫ = 0) (φ : Vec n → ℝ) (μY : Measure (Vec N))
    [IsProbabilityMeasure μY]
    (hμY : μY = (gaussVec N).withDensity (fun x => ENNReal.ofReal ((φ ∘ emb f) x)))
    (hY : ∀ a, AllLp μY (fun y => ((y a : ℝ) : ℂ)))
    (hP : ∀ Z, W.starProjection Z = emb f (coords f Z))
    (hlaw : bulkLawOn W φ = μY.map (emb f)) (ya yb : Vec r) (j : ℕ) (G : Mat n) :
    ∫ q, bulkV W (cplx (emb e ya) (emb e yb)) q.1 q.2.1 G q.2.2 ^ j
        ∂((bulkLawOn W φ).prod ((gaussVec n).prod (goe n))) =
      ∑ c ∈ Finset.range (j + 1), ((j.choose c : ℂ) * (1 / 2 : ℂ) ^ (j - c)) *
        mixedChaos (φ ∘ emb f) (Lmat (N := N) (wc ya yb)) (j - c) c
          (Tmap f e G).1 (Tmap f e G).2 := by
  have h1 : (μY.map (emb f)).prod ((gaussVec n).prod (goe n)) =
      (μY.prod ((gaussVec n).prod (goe n))).map (Prod.map (emb f) id) := by
    rw [← Measure.map_prod_map _ _ (measurable_emb f) measurable_id, Measure.map_id]
  have hmV : Measurable (fun q : Vec n × (Vec n × Mat n) =>
      bulkV W (cplx (emb e ya) (emb e yb)) q.1 q.2.1 G q.2.2 ^ j) := by
    unfold bulkV bilin cMat cplx
    fun_prop
  rw [hlaw, h1, integral_map ((measurable_emb f).prodMap measurable_id).aemeasurable
    hmV.aestronglyMeasurable]
  simp only [Prod.map_fst, Prod.map_snd, id_eq]
  simp_rw [bulkV_eq W f e _ _ G _ ya yb (hP _)]
  have h2 : μY.prod ((gaussVec N).prod ((goe N).prod (gaussVec (N * r)))) =
      (μY.prod ((gaussVec n).prod (goe n))).map
        (Prod.map id (Prod.map (coords f) (Tmap f e))) := by
    rw [← Measure.map_prod_map _ _ measurable_id
      ((measurable_coords f).prodMap (measurable_Tmap f e)), Measure.map_id,
      ← Measure.map_prod_map _ _ (measurable_coords f) (measurable_Tmap f e),
      map_coords f hf, goe_block f e hf he hfe]
  have h3 := integral_map (μ := μY.prod ((gaussVec n).prod (goe n)))
    (measurable_id.prodMap ((measurable_coords f).prodMap (measurable_Tmap f e))).aemeasurable
    (measurable_PhiR_pow (Tmap f e G).1 (Lmat (N := N) (wc ya yb)) (Tmap f e G).2
      j).aestronglyMeasurable
  rw [← h2] at h3
  simp only [Prod.map_fst, Prod.map_snd, id_eq] at h3
  rw [← h3]
  have h4 := (measurePreserving_prodAssoc μY (gaussVec N)
    ((goe N).prod (gaussVec (N * r)))).integral_comp'
    (fun q => PhiR (Tmap f e G).1 (Lmat (N := N) (wc ya yb)) (Tmap f e G).2
      ((q.1, q.2.1), q.2.2) ^ j)
  rw [← h4]
  have hbp : μY.prod (gaussVec N) = bulkPair N (φ ∘ emb f) := by rw [hμY]; rfl
  simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
  rw [hbp]
  exact reduced_moment (φ ∘ emb f) hμY hY _ _ _ j

/-! ### Subspace setup -/

lemma orthonormal_coe {n : ℕ} {W : Submodule ℝ (Vec n)} {N : ℕ}
    (bW : OrthonormalBasis (Fin N) ℝ W) : Orthonormal ℝ (fun a => (bW a : Vec n)) :=
  bW.orthonormal.comp_linearIsometry W.subtypeₗᵢ

lemma starProj_eq_emb {n : ℕ} {W : Submodule ℝ (Vec n)} {N : ℕ}
    (bW : OrthonormalBasis (Fin N) ℝ W) (Z : Vec n) :
    W.starProjection Z = emb (fun a => (bW a : Vec n)) (coords (fun a => (bW a : Vec n)) Z) := by
  rw [OrthonormalBasis.starProjection_eq_sum_rankOne bW]
  simp [emb, coords, InnerProductSpace.rankOne_apply]

lemma mem_eq_emb {n : ℕ} {W : Submodule ℝ (Vec n)} {N : ℕ}
    (bW : OrthonormalBasis (Fin N) ℝ W) {x : Vec n} (hx : x ∈ W) :
    x = emb (fun a => (bW a : Vec n)) (coords (fun a => (bW a : Vec n)) x) := by
  rw [← starProj_eq_emb, Submodule.starProjection_eq_self_iff.2 hx]

lemma inner_emb {n N : ℕ} {f : Fin N → Vec n} (hf : Orthonormal ℝ f) (u y : Vec N) :
    ⟪emb f u, emb f y⟫ = ⟪u, y⟫ := by
  unfold emb
  rw [hf.inner_sum, inner_eq_sum]
  simp

lemma norm_emb {n N : ℕ} {f : Fin N → Vec n} (hf : Orthonormal ℝ f) (u : Vec N) :
    ‖emb f u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_emb hf]

lemma subGauss_eq {n : ℕ} {W : Submodule ℝ (Vec n)} {N : ℕ}
    (bW : OrthonormalBasis (Fin N) ℝ W) :
    subGauss W = (gaussVec N).map (emb (fun a => (bW a : Vec n))) := by
  set f := fun a => (bW a : Vec n)
  have h : (W.starProjection : Vec n → Vec n) = emb f ∘ coords f := by
    funext Z; exact starProj_eq_emb bW Z
  rw [subGauss, h, ← Measure.map_map (measurable_emb f) (measurable_coords f),
    map_coords f (orthonormal_coe bW)]

lemma withDensity_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    {g : α → β} (hg : Measurable g) {ρ : β → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.map g).withDensity ρ = (μ.withDensity (ρ ∘ g)).map g := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hg hs, withDensity_apply _ (hg hs),
    setLIntegral_map hs hρ hg]
  rfl

lemma bulkLaw_eq {n : ℕ} {W : Submodule ℝ (Vec n)} {N : ℕ}
    (bW : OrthonormalBasis (Fin N) ℝ W) {φ : Vec n → ℝ} (hφ : Measurable φ) :
    bulkLawOn W φ = ((gaussVec N).withDensity
      (fun x => ENNReal.ofReal ((φ ∘ emb (fun a => (bW a : Vec n))) x))).map
        (emb (fun a => (bW a : Vec n))) := by
  rw [bulkLawOn, subGauss_eq bW]
  exact withDensity_map_eq (ρ := fun x => ENNReal.ofReal (φ x)) _ (measurable_emb _)
    (ENNReal.measurable_ofReal.comp hφ)

lemma isBulk_of_SG {n : ℕ} {W : Submodule ℝ (Vec n)} {N : ℕ}
    (bW : OrthonormalBasis (Fin N) ℝ W) {φ : Vec n → ℝ} {σ : ℝ}
    (hφ : IsSGDensityOn W φ σ B1) :
    IsBulkDensity N (φ ∘ emb (fun a => (bW a : Vec n))) σ := by
  set f := fun a => (bW a : Vec n)
  obtain ⟨hm, hnn, hint, hae, hsg⟩ := hφ
  have hsub := subGauss_eq bW
  refine ⟨hm.comp (measurable_emb f), fun x => hnn _, ?_, ?_, ?_⟩
  · rw [← hint, hsub, integral_map (measurable_emb f).aemeasurable hm.aestronglyMeasurable]
    rfl
  · rw [hsub] at hae
    exact ae_of_ae_map (measurable_emb f).aemeasurable hae
  · intro u hu q hq
    have h := hsg (emb f u) (by rw [norm_emb (orthonormal_coe bW), hu]) q hq
    rw [bulkLaw_eq bW hm, eLpNorm_map_measure (by fun_prop) (measurable_emb f).aemeasurable] at h
    refine le_of_eq_of_le ?_ h
    congr 1
    funext y
    simp only [Function.comp_apply]
    rw [inner_emb (orthonormal_coe bW)]

section Density
variable {N : ℕ} {φ : Vec N → ℝ} {σ : ℝ}

lemma isProb_of_bulk (hφ : IsBulkDensity N φ σ) :
    IsProbabilityMeasure ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x))) := by
  obtain ⟨hm, hnn, hint, -, -⟩ := hφ
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (by rw [hint]; simp))
      (Filter.Eventually.of_forall hnn), hint, ENNReal.ofReal_one]

lemma sigma_nonneg (hφ : IsBulkDensity N φ σ) : 0 ≤ σ := by
  obtain ⟨hm, hnn, hint, hae, -⟩ := hφ
  have h : ∫ x, φ x ∂(gaussVec N) ≤ ∫ _x, Real.exp σ ∂(gaussVec N) :=
    integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) (integrable_const _) hae
  rw [hint, integral_const, probReal_univ, one_smul] at h
  by_contra hneg
  push Not at hneg
  have := Real.exp_lt_exp.2 hneg
  rw [Real.exp_zero] at this
  linarith

lemma allLp_bulk (hφ : IsBulkDensity N φ σ) (a : Fin N) :
    AllLp ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x)))
      (fun y => ((y a : ℝ) : ℂ)) := by
  have hP := isProb_of_bulk hφ
  obtain ⟨-, -, -, -, hsg⟩ := hφ
  intro p hp
  set q : ℝ := max 1 p.toReal
  have hq : 1 ≤ q := le_max_left _ _
  have h := hsg (EuclideanSpace.single a 1) (by simp) q hq
  have hfun : (fun Y : Vec N => ⟪EuclideanSpace.single a (1 : ℝ), Y⟫) = fun Y => Y a := by
    funext Y; rw [EuclideanSpace.inner_single_left]; simp
  rw [hfun] at h
  have hmem : MemLp (fun Y : Vec N => Y a) (ENNReal.ofReal q)
      ((gaussVec N).withDensity (fun x => ENNReal.ofReal (φ x))) :=
    ⟨by fun_prop, lt_of_le_of_lt h ENNReal.ofReal_lt_top⟩
  have hpq : p ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_toReal hp]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact (hmem.mono_exponent hpq).ofReal

end Density

/-! ### Arithmetic -/

lemma term_le (L ρ X : ℝ) (m c : ℕ) (hL0 : 0 ≤ L) (hLρ : L ≤ ρ) (hX : 1 ≤ X) :
    L ^ c * X ^ ((m : ℝ) + (c : ℝ) / 2) ≤ (ρ ^ 2 + X) ^ (m + c) := by
  set Y := ρ ^ 2 + X with hYdef
  have hY1 : 1 ≤ Y := by nlinarith [sq_nonneg ρ]
  have hY0 : 0 < Y := by linarith
  have h1 : L ≤ Y ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    calc L ≤ |ρ| := hLρ.trans (le_abs_self ρ)
      _ = Real.sqrt (ρ ^ 2) := (Real.sqrt_sq_eq_abs ρ).symm
      _ ≤ Real.sqrt Y := Real.sqrt_le_sqrt (by linarith)
  have h2 : L ^ c ≤ Y ^ ((c : ℝ) / 2) := by
    calc L ^ c ≤ (Y ^ ((1 : ℝ) / 2)) ^ c := pow_le_pow_left₀ hL0 h1 c
      _ = Y ^ ((c : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
        ring_nf
  have h3 : X ^ ((m : ℝ) + (c : ℝ) / 2) ≤ Y ^ ((m : ℝ) + (c : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith) (by linarith [sq_nonneg ρ]) (by positivity)
  calc L ^ c * X ^ ((m : ℝ) + (c : ℝ) / 2) ≤ Y ^ ((c : ℝ) / 2) * Y ^ ((m : ℝ) + (c : ℝ) / 2) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = Y ^ (m + c) := by
      rw [← Real.rpow_add hY0, ← Real.rpow_natCast]
      congr 1
      push_cast
      ring

lemma final_arith (B ρ σ p L : ℝ) (k j : ℕ) (hB : 0 < B) (hL0 : 0 ≤ L) (hLρ : L ≤ ρ)
    (hσ : 0 ≤ σ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k) (hp : 2 * (k : ℝ) ≤ p) :
    ∑ c ∈ Finset.range (j + 1), ((j.choose c : ℝ) * (1 / 2 : ℝ) ^ (j - c)) *
        (L ^ c * (B * (j : ℝ)) ^ j *
          (σ + 12 * (j : ℝ) ^ 2 + (j : ℝ) * (p / j) + (j : ℝ)) ^ (((j - c : ℕ) : ℝ) + (c : ℝ) / 2))
      ≤ (72 * B * j * (σ + ρ ^ 2 + (k : ℝ) ^ 2 + p)) ^ j := by
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hjk : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
  have hp0 : 0 ≤ p := by linarith
  set X := σ + 12 * (j : ℝ) ^ 2 + (j : ℝ) * (p / j) + (j : ℝ) with hX
  have hXp : X = σ + 12 * (j : ℝ) ^ 2 + p + j := by
    rw [hX, mul_div_cancel₀ _ (by linarith)]
  have hX1 : 1 ≤ X := by rw [hXp]; nlinarith
  set K := (B * (j : ℝ)) ^ j * (ρ ^ 2 + X) ^ j
  have hterm : ∀ c ∈ Finset.range (j + 1),
      ((j.choose c : ℝ) * (1 / 2 : ℝ) ^ (j - c)) *
        (L ^ c * (B * (j : ℝ)) ^ j * X ^ (((j - c : ℕ) : ℝ) + (c : ℝ) / 2)) ≤
      ((j.choose c : ℝ) * (1 / 2 : ℝ) ^ (j - c)) * K := by
    intro c hc
    have hcj : c ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
    have h := term_le L ρ X (j - c) c hL0 hLρ hX1
    rw [Nat.sub_add_cancel hcj] at h
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc L ^ c * (B * (j : ℝ)) ^ j * X ^ (((j - c : ℕ) : ℝ) + (c : ℝ) / 2)
        = (B * (j : ℝ)) ^ j * (L ^ c * X ^ (((j - c : ℕ) : ℝ) + (c : ℝ) / 2)) := by ring
      _ ≤ (B * (j : ℝ)) ^ j * (ρ ^ 2 + X) ^ j :=
          mul_le_mul_of_nonneg_left h (by positivity)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum : ∑ c ∈ Finset.range (j + 1), ((j.choose c : ℝ) * (1 / 2 : ℝ) ^ (j - c)) =
      (3 / 2 : ℝ) ^ j := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, add_pow]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [hsum]
  have hY : ρ ^ 2 + X ≤ 48 * (σ + ρ ^ 2 + (k : ℝ) ^ 2 + p) := by
    rw [hXp]
    have : (j : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ρ]
  calc (3 / 2 : ℝ) ^ j * K = ((3 / 2) * B * j * (ρ ^ 2 + X)) ^ j := by
        simp only [K]; rw [← mul_pow, ← mul_pow]; ring_nf
    _ ≤ (72 * B * j * (σ + ρ ^ 2 + (k : ℝ) ^ 2 + p)) ^ j := by
        refine pow_le_pow_left₀ (by positivity) ?_ j
        have hBj : 0 ≤ B * j := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hY hBj]

lemma norm_wc_sq_le {n r : ℕ} {e : Fin r → Vec n} (he : Orthonormal ℝ e) (a b : Vec n) :
    ∑ c, ‖wc (coords e a) (coords e b) c‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have h1 := he.sum_inner_products_le a (s := Finset.univ)
  have h2 := he.sum_inner_products_le b (s := Finset.univ)
  have h : ∀ c, ‖wc (coords e a) (coords e b) c‖ ^ 2 = ‖⟪e c, a⟫‖ ^ 2 + ‖⟪e c, b⟫‖ ^ 2 := by
    intro c
    rw [Complex.sq_norm, wc, mul_comm I, Complex.normSq_add_mul_I]
    simp [coords, sq_abs]
  simp_rw [h, Finset.sum_add_distrib]
  linarith

end VSPSqrt.Lemma43Aux

open VSPSqrt VSPSqrt.Lemma43Aux MeasureTheory ProbabilityTheory Complex in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (E : Submodule ℝ (Vec n)) (φ : Vec n → ℝ) (σ : ℝ),
      IsSGDensityOn Eᗮ φ σ B1 →
      ∀ (k : ℕ) (a b : Vec n), a ∈ E → b ∈ E →
      ∀ j : ℕ, 1 ≤ j → j ≤ 2 * k → ∀ p : ℝ, 2 * (k : ℝ) ≤ p →
        eLpNorm (tiltedMoment E φ j a b) (ENNReal.ofReal (p / j)) (goe n) ≤
          ENNReal.ofReal ((C * j * (σ + (‖a‖ ^ 2 + ‖b‖ ^ 2) + (k : ℝ) ^ 2 + p)) ^ j) := by
  obtain ⟨B, hB, hprop⟩ := proposition_7_5
  refine ⟨72 * B, by positivity, ?_⟩
  intro n E φ σ hφ k a b ha hb j hj1 hj2 p hp
  set N := Module.finrank ℝ (Eᗮ : Submodule ℝ (Vec n))
  set r := Module.finrank ℝ E
  set bW := stdOrthonormalBasis ℝ (Eᗮ : Submodule ℝ (Vec n))
  set bE := stdOrthonormalBasis ℝ E
  set f : Fin N → Vec n := fun a => (bW a : Vec n)
  set e : Fin r → Vec n := fun c => (bE c : Vec n)
  have hf : Orthonormal ℝ f := orthonormal_coe bW
  have he : Orthonormal ℝ e := orthonormal_coe bE
  have hfe : ∀ a c, ⟪f a, e c⟫ = 0 := fun a c =>
    Submodule.inner_left_of_mem_orthogonal (bE c).2 (bW a).2
  set φ' := φ ∘ emb f
  have hbulk : IsBulkDensity N φ' σ := isBulk_of_SG bW hφ
  have hσ := sigma_nonneg hbulk
  have hprob := isProb_of_bulk hbulk
  set ya := coords e a
  set yb := coords e b
  set L := Lmat (N := N) (wc ya yb)
  set κ : ℕ → ℝ := fun c => (j.choose c : ℝ) * (1 / 2 : ℝ) ^ (j - c)
  set F : Mat N × Vec (N * r) → ℂ := fun H => ∑ c ∈ Finset.range (j + 1),
    ((κ c : ℝ) : ℂ) * mixedChaos φ' L (j - c) c H.1 H.2
  have hT : tiltedMoment E φ j a b = F ∘ Tmap f e := by
    funext G
    have hab : cplx a b = cplx (emb e ya) (emb e yb) := by
      congr 1
      · exact mem_eq_emb bE ha
      · exact mem_eq_emb bE hb
    unfold tiltedMoment
    rw [hab, transport_moment _ f e hf he hfe φ _ rfl (allLp_bulk hbulk) (starProj_eq_emb bW)
      (bulkLaw_eq bW hφ.1) ya yb j G]
    simp only [F, Function.comp_apply, κ]
    push_cast
    rfl
  have hmeasF : ∀ c, Measurable (fun H : Mat N × Vec (N * r) =>
      ((κ c : ℝ) : ℂ) * mixedChaos φ' L (j - c) c H.1 H.2) :=
    fun c => measurable_const.mul (measurable_mixedChaos φ' L (j - c) c)
  have hFm : Measurable F := Finset.measurable_sum _ fun c _ => hmeasF c
  rw [hT, ← eLpNorm_map_measure hFm.aestronglyMeasurable (measurable_Tmap f e).aemeasurable,
    goe_block f e hf he hfe]
  have hj : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hq1 : 1 ≤ p / j := by
    rw [le_div_iff₀ (by linarith)]
    have : (j : ℝ) ≤ 2 * k := by exact_mod_cast hj2
    linarith
  have hsplit : F = ∑ c ∈ Finset.range (j + 1), (fun H : Mat N × Vec (N * r) =>
      ((κ c : ℝ) : ℂ) * mixedChaos φ' L (j - c) c H.1 H.2) := by
    funext H; simp [F, Finset.sum_apply]
  rw [hsplit]
  refine (eLpNorm_sum_le (fun c _ => (hmeasF c).aestronglyMeasurable)
    (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq1)).trans ?_
  set ρ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  have hρ2 : ρ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hLρ : ‖(L : EuclideanSpace ℂ (Fin (N * r)) →L[ℂ] EuclideanSpace ℂ (Fin N))‖ ≤ ρ :=
    (norm_Lmat_le _).trans (Real.sqrt_le_sqrt (norm_wc_sq_le he a b))
  have hκ : ∀ c, 0 ≤ κ c := fun c => by positivity
  have hterm : ∀ c ∈ Finset.range (j + 1),
      eLpNorm (fun H : Mat N × Vec (N * r) => ((κ c : ℝ) : ℂ) * mixedChaos φ' L (j - c) c H.1 H.2)
        (ENNReal.ofReal (p / j)) ((goe N).prod (gaussVec (N * r))) ≤
      ENNReal.ofReal (κ c * (‖L‖ ^ c * (B * (j : ℝ)) ^ j *
          (σ + 12 * (j : ℝ) ^ 2 + (j : ℝ) * (p / j) + (j : ℝ)) ^
            (((j - c : ℕ) : ℝ) + (c : ℝ) / 2))) := by
    intro c hc
    have hcj : c ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
    have h75 := hprop N (N * r) φ' σ hσ hbulk L (j - c) c (by omega) (p / j) hq1
    rw [Nat.sub_add_cancel hcj] at h75
    have hs : (fun H : Mat N × Vec (N * r) => ((κ c : ℝ) : ℂ) * mixedChaos φ' L (j - c) c H.1 H.2)
        = ((κ c : ℝ) : ℂ) • (fun H : Mat N × Vec (N * r) => mixedChaos φ' L (j - c) c H.1 H.2) := by
      funext H; simp
    rw [hs, eLpNorm_const_smul, ENNReal.ofReal_mul (hκ c)]
    have hn : ‖((κ c : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (κ c) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (hκ c)]
    rw [hn]
    exact mul_le_mul_right h75 _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hκ c) (by positivity))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := final_arith B ρ σ p ‖L‖ k j hB (norm_nonneg _) hLρ hσ hj1 hj2 hp
  rw [hρ2] at this
  convert this using 3
