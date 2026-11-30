-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.convex_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:49:18.184472+00:00
-- url     : https://prove2.me/submissions/7b1af348-8e5c-4b41-a4c9-270ce0f1de39

import Mathlib
import Definitions.hex_4a.hex_bf.Def_OnlineCarpoolingLei_Oblivious_Model
import Definitions.hex_86.hex_0d.Def_OnlineCarpoolingLei_Oblivious_ConvexOrder
import Definitions.hex_d7.hex_9f.Def_OnlineCarpoolingLei_Oblivious_Majorant
import Theorems.hex_1f.hex_f2.Thm_OnlineCarpoolingLei_Oblivious_allowed_move
import Theorems.hex_b6.hex_cd.Thm_OnlineCarpoolingLei_Oblivious_gaussian_transform
open MeasureTheory ProbabilityTheory
open OnlineCarpoolingLei.Oblivious
namespace A61
variable {n : ℕ}
lemma ip_vecR (e : Edge n) (x : Fin n → ℝ) : ip x e.vecR = x e.u - x e.v := by
  simp [ip, Edge.vecR, Edge.vecZ, mul_sub, Finset.sum_sub_distrib]
lemma vecR_u (e : Edge n) : e.vecR e.u = 1 := by
  simp [Edge.vecR, Edge.vecZ, e.ne]
lemma vecR_v (e : Edge n) : e.vecR e.v = -1 := by
  simp [Edge.vecR, Edge.vecZ, e.ne.symm]
lemma ip_self (e : Edge n) : ip e.vecR e.vecR = 2 := by
  rw [ip_vecR, vecR_u, vecR_v]; norm_num
lemma ip_add_smul (e : Edge n) (y : Fin n → ℝ) (c : ℝ) :
    ip (y + c • e.vecR) e.vecR = ip y e.vecR + 2 * c := by
  rw [ip_vecR, ip_vecR]; simp [vecR_u, vecR_v]; ring
lemma ip_perp (e : Edge n) (x : Fin n → ℝ) : ip (perp e x) e.vecR = 0 := by
  unfold perp
  rw [sub_eq_add_neg, ← neg_smul, ip_add_smul]; ring
lemma perp_decomp (e : Edge n) (x : Fin n → ℝ) :
    perp e x + (ip x e.vecR / 2) • e.vecR = x := by
  unfold perp; funext i; simp; ring
lemma perp_add_smul (e : Edge n) (y : Fin n → ℝ) (c : ℝ) :
    perp e (y + c • e.vecR) = perp e y := by
  unfold perp; rw [ip_add_smul]; funext i; simp; ring
lemma hasGaussianLaw_gamma : HasGaussianLaw (fun x : Fin n → ℝ => fun i => x i) (gamma n) := by
  have hX : ∀ i : Fin n, HasGaussianLaw (fun x : Fin n → ℝ => x i) (gamma n) := by
    intro i
    refine ⟨?_⟩
    have : (gamma n).map (fun x : Fin n → ℝ => x i) = gaussianReal 0 50 :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 50) i).map_eq
    rw [this]; infer_instance
  have hI : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) (gamma n) := by
    have := iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 50)
      (X := fun _ : Fin n => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
    simpa [gamma] using this
  exact iIndepFun.hasGaussianLaw hX hI
lemma memLp_coord (j : Fin n) : MemLp (fun x : Fin n → ℝ => x j) 2 (gamma n) :=
  (hasGaussianLaw_gamma.eval j).memLp_two
instance : IsProbabilityMeasure (gamma n) := by unfold gamma; infer_instance
lemma cov_coord (j k : Fin n) :
    cov[fun x : Fin n → ℝ => x j, fun x => x k; gamma n] = if j = k then 50 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (memLp_coord j).aemeasurable.aestronglyMeasurable.aemeasurable]
    have : (gamma n).map (fun x : Fin n → ℝ => x j) = gaussianReal 0 50 :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 50) j).map_eq
    rw [← variance_id_map (measurable_pi_apply j).aemeasurable, this, variance_id_gaussianReal]; norm_num
  · have hI : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) => x i) (gamma n) := by
      have := iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 50)
        (X := fun _ : Fin n => (id : ℝ → ℝ)) (fun _ => aemeasurable_id)
      simpa [gamma] using this
    exact (hI.indepFun h).covariance_eq_zero (memLp_coord j) (memLp_coord k)
lemma cov_lin (a b : Fin n → ℝ) :
    cov[fun x : Fin n → ℝ => ∑ j, a j * x j, fun x => ∑ j, b j * x j; gamma n] =
      50 * ∑ j, a j * b j := by
  rw [covariance_fun_sum_fun_sum (fun j => (memLp_coord j).const_mul (a j))
    (fun j => (memLp_coord j).const_mul (b j))]
  simp only [covariance_const_mul_left, covariance_const_mul_right, cov_coord]
  simp [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]
lemma perp_coeff (e : Edge n) (x : Fin n → ℝ) (i : Fin n) :
    perp e x i = ∑ j, ((if j = i then 1 else 0) - (1 / 2) * e.vecR j * e.vecR i) * x j := by
  simp only [perp, ip, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring
lemma ip_coeff (e : Edge n) (x : Fin n → ℝ) : ip x e.vecR = ∑ j, e.vecR j * x j := by
  simp only [ip, mul_comm]
lemma indep_perp (e : Edge n) :
    IndepFun (perp e) (fun x => ip x e.vecR) (gamma n) := by
  set a : Fin n → Fin n → ℝ := fun i j => (if j = i then 1 else 0) - (1 / 2) * e.vecR j * e.vecR i
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) × (Unit → ℝ) :=
    (LinearMap.pi fun i => ∑ j, a i j • LinearMap.proj j).prod
      (LinearMap.pi fun _ : Unit => ∑ j, e.vecR j • LinearMap.proj j)
  have hL : ∀ x, L x = (fun i => ∑ j, a i j * x j, fun _ => ∑ j, e.vecR j * x j) := by
    intro x; refine Prod.ext ?_ ?_ <;> funext i <;> simp [L]
  have hG := hasGaussianLaw_gamma.map_fun (LinearMap.toContinuousLinearMap L)
  have hG' : HasGaussianLaw (fun x : Fin n → ℝ =>
      (fun i => ∑ j, a i j * x j, fun _ : Unit => ∑ j, e.vecR j * x j)) (gamma n) := by
    have hfeq : (fun ω : Fin n → ℝ => (LinearMap.toContinuousLinearMap L) fun i => ω i) =
        (fun x : Fin n → ℝ => (fun i => ∑ j, a i j * x j, fun _ : Unit => ∑ j, e.vecR j * x j)) := by
      funext x; exact hL x
    rw [hfeq] at hG; exact hG
  have hcov : ∀ (i : Fin n) (k : Unit),
      cov[fun x : Fin n → ℝ => ∑ j, a i j * x j, fun x => ∑ j, e.vecR j * x j; gamma n] = 0 := by
    intro i _
    rw [cov_lin]
    have h2 := ip_self e
    simp only [ip] at h2
    have : ∑ j, a i j * e.vecR j = e.vecR i - (1 / 2) * e.vecR i * ∑ j, e.vecR j * e.vecR j := by
      simp only [a, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, h2]; ring
  have hI := hG'.indepFun_of_covariance_eval (X := fun i (x : Fin n → ℝ) => ∑ j, a i j * x j)
    (Y := fun (_ : Unit) (x : Fin n → ℝ) => ∑ j, e.vecR j * x j) hcov
  have h1 : (fun x : Fin n → ℝ => fun i => ∑ j, a i j * x j) = perp e := by
    funext x i; rw [perp_coeff]
  rw [h1] at hI
  have h3 := hI.comp (φ := id) (ψ := fun g : Unit → ℝ => g ()) measurable_id (measurable_pi_apply () : Measurable fun g : Unit → ℝ => g ())
  convert h3 using 1 <;> first | rfl | (funext x; exact ip_coeff e x)
lemma map_ip (e : Edge n) : (gamma n).map (fun x => ip x e.vecR) = gaussianReal 0 100 := by
  have hZ : HasGaussianLaw (fun x : Fin n → ℝ => ∑ j, e.vecR j * x j) (gamma n) := by
    have := hasGaussianLaw_gamma.map_fun
      (LinearMap.toContinuousLinearMap (∑ j, e.vecR j • LinearMap.proj j :
        (Fin n → ℝ) →ₗ[ℝ] ℝ))
    have hfeq : (fun ω : Fin n → ℝ => (LinearMap.toContinuousLinearMap
        (∑ j, e.vecR j • LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)) fun i => ω i) =
        (fun x : Fin n → ℝ => ∑ j, e.vecR j * x j) := by
      funext x; simp
    rw [hfeq] at this; exact this
  have hfun : (fun x : Fin n → ℝ => ip x e.vecR) = fun x => ∑ j, e.vecR j * x j := by
    funext x; exact ip_coeff e x
  rw [hfun, hZ.map_eq_gaussianReal]
  have hmean : ∫ x, ∑ j, e.vecR j * x j ∂(gamma n) = 0 := by
    rw [integral_finsetSum _ (fun j _ => ((memLp_coord j).integrable one_le_two).const_mul _)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul]
    have : (gamma n).map (fun x : Fin n → ℝ => x j) = gaussianReal 0 50 :=
      (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 50) j).map_eq
    have h0 : ∫ x, x j ∂(gamma n) = 0 := by
      have h := integral_map (μ := gamma n) (measurable_pi_apply j).aemeasurable
        (f := fun y : ℝ => y) aestronglyMeasurable_id
      rw [this, integral_id_gaussianReal] at h
      simpa using h.symm
    rw [h0, mul_zero]
  have hvar : Var[fun x : Fin n → ℝ => ∑ j, e.vecR j * x j; gamma n] = 100 := by
    rw [← covariance_self hZ.aemeasurable, cov_lin]
    have h2 := ip_self e
    simp only [ip] at h2
    rw [h2]; norm_num
  rw [hmean, hvar]
  congr 1
  ext; simp
lemma measurable_ip (e : Edge n) : Measurable (fun x : Fin n → ℝ => ip x e.vecR) := by
  unfold ip; fun_prop
lemma measurable_perp (e : Edge n) : Measurable (perp e) := by
  unfold perp
  have := measurable_ip e
  fun_prop
lemma gamma_decomp (e : Edge n) (F : (Fin n → ℝ) → ENNReal) (hF : Measurable F) :
    ∫⁻ x, F x ∂gamma n =
      ∫⁻ x, ∫⁻ z, F (perp e x + (z / 2) • e.vecR) ∂gaussianReal 0 100 ∂gamma n := by
  set Φ : (Fin n → ℝ) × ℝ → ENNReal := fun p => F (p.1 + (p.2 / 2) • e.vecR) with hΦdef
  have hΦ : Measurable Φ := hF.comp (by fun_prop)
  have hp := measurable_perp e
  have hi := measurable_ip e
  have h1 : ∫⁻ x, F x ∂gamma n = ∫⁻ x, Φ (perp e x, ip x e.vecR) ∂gamma n := by
    congr 1; funext x; simp only [hΦdef, perp_decomp]
  rw [h1, ← lintegral_map hΦ (hp.prodMk hi),
    (indepFun_iff_map_prod_eq_prod_map_map hp.aemeasurable hi.aemeasurable).1 (indep_perp e),
    map_ip, lintegral_prod _ hΦ.aemeasurable, lintegral_map hΦ.lintegral_prod_right' hp]
end A61
open MeasureTheory ProbabilityTheory Set
open OnlineCarpoolingLei.Oblivious
namespace A61
variable {n : ℕ}
lemma f_cont {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) : Continuous f :=
  continuousOn_univ.mp (hf.2.1.continuousOn isOpen_univ)
lemma gline_shift (e : Edge n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (t : ℝ) :
    gLine f e (perp e x) (ip x e.vecR + t) = f (x + (t / 2) • e.vecR) := by
  show f (perp e x + ((ip x e.vecR + t) / 2) • e.vecR) = _
  rw [add_div, add_smul, ← add_assoc, perp_decomp]
lemma gline_convex (e : Edge n) {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) (y : Fin n → ℝ) :
    ConvexOn ℝ univ (gLine f e y) := by
  refine ⟨convex_univ, fun a _ b _ p q hp hq hpq => ?_⟩
  have h := hf.2.1.2 (mem_univ (y + (a / 2) • e.vecR)) (mem_univ (y + (b / 2) • e.vecR)) hp hq hpq
  have harg : y + ((p • a + q • b) / 2) • e.vecR =
      p • (y + (a / 2) • e.vecR) + q • (y + (b / 2) • e.vecR) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(y i)) * hpq
  show f (y + ((p • a + q • b) / 2) • e.vecR) ≤ p • f (y + (a / 2) • e.vecR) + q • f (y + (b / 2) • e.vecR)
  rw [harg]; exact h
lemma gline_nonneg (e : Edge n) {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) (y : Fin n → ℝ) (s : ℝ) :
    0 ≤ gLine f e y s := hf.1 _
lemma gline_cont (e : Edge n) {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) (y : Fin n → ℝ) :
    Continuous (gLine f e y) := by
  have hc := f_cont hf
  unfold gLine; fun_prop
lemma cvx_inf {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → ℝ → ℝ) (C : Set ℝ)
    (hC : Convex ℝ C) (hatt : ∀ y, ∃ ξ ∈ C, IsMinOn (h y) C ξ) (h0 : ∀ y ξ, 0 ≤ h y ξ)
    (hcv : ∀ (y0 y1 : E) (ξ0 ξ1 a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      h (a • y0 + b • y1) (a * ξ0 + b * ξ1) ≤ a * h y0 ξ0 + b * h y1 ξ1) :
    ConvexOn ℝ univ (fun y => sInf (h y '' C)) := by
  have hval : ∀ y ξ, ξ ∈ C → IsMinOn (h y) C ξ → sInf (h y '' C) = h y ξ := by
    intro y ξ hξ hmin
    refine IsLeast.csInf_eq ⟨mem_image_of_mem _ hξ, ?_⟩
    rintro _ ⟨η, hη, rfl⟩; exact hmin hη
  refine ⟨convex_univ, fun y0 _ y1 _ a b ha hb hab => ?_⟩
  obtain ⟨ξ0, hξ0, hm0⟩ := hatt y0
  obtain ⟨ξ1, hξ1, hm1⟩ := hatt y1
  simp only [smul_eq_mul]
  rw [hval y0 ξ0 hξ0 hm0, hval y1 ξ1 hξ1 hm1]
  have hmem : a * ξ0 + b * ξ1 ∈ C := by
    have := hC hξ0 hξ1 ha hb hab; simpa [smul_eq_mul] using this
  calc sInf (h (a • y0 + b • y1) '' C) ≤ h (a • y0 + b • y1) (a * ξ0 + b * ξ1) := by
        refine csInf_le ⟨0, ?_⟩ (mem_image_of_mem _ hmem)
        rintro _ ⟨η, _, rfl⟩; exact h0 _ _
    _ ≤ _ := hcv y0 y1 ξ0 ξ1 a b ha hb hab
lemma ip_lin (x0 x1 w : Fin n → ℝ) (a b : ℝ) : ip (a • x0 + b • x1) w = a * ip x0 w + b * ip x1 w := by
  simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring
lemma perp_lin (e : Edge n) (x0 x1 : Fin n → ℝ) (a b : ℝ) :
    perp e (a • x0 + b • x1) = a • perp e x0 + b • perp e x1 := by
  unfold perp; rw [ip_lin]; funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
lemma perp_perp (e : Edge n) (x : Fin n → ℝ) : perp e (perp e x) = perp e x := by
  show perp e x - ((1 / 2) * ip (perp e x) e.vecR) • e.vecR = perp e x
  rw [ip_perp]; simp
lemma hK_cv (e : Edge n) {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) (c : ℝ) (x0 x1 : Fin n → ℝ)
    (ξ0 ξ1 a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    gLine f e (perp e (a • x0 + b • x1)) ((a * ξ0 + b * ξ1) + c) ≤
      a * gLine f e (perp e x0) (ξ0 + c) + b * gLine f e (perp e x1) (ξ1 + c) := by
  have h := hf.2.1.2 (mem_univ (perp e x0 + ((ξ0 + c) / 2) • e.vecR))
    (mem_univ (perp e x1 + ((ξ1 + c) / 2) • e.vecR)) ha hb hab
  have harg : perp e (a • x0 + b • x1) + (((a * ξ0 + b * ξ1) + c) / 2) • e.vecR =
      a • (perp e x0 + ((ξ0 + c) / 2) • e.vecR) + b • (perp e x1 + ((ξ1 + c) / 2) • e.vecR) := by
    rw [perp_lin]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(c / 2) * e.vecR i) * hab
  show f (perp e (a • x0 + b • x1) + (((a * ξ0 + b * ξ1) + c) / 2) • e.vecR) ≤ _
  rw [harg]; exact h
noncomputable def Ff (e : Edge n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  sInf ((fun r : ℝ => f (x + r • e.vecR)) '' Icc (-1) 1)
lemma slide_eq (e : Edge n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    slideMin (gLine f e (perp e x)) (ip x e.vecR) = Ff e f x := by
  unfold slideMin Ff; congr 1; ext w; simp only [mem_image, mem_Icc]; constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    refine ⟨(t - ip x e.vecR) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have := gline_shift e f x (t - ip x e.vecR)
    rw [add_sub_cancel] at this; rw [this]
  · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
    refine ⟨ip x e.vecR + 2 * r, ⟨by linarith, by linarith⟩, ?_⟩
    rw [gline_shift]; congr 3; ring
lemma psiF_eq (e : Edge n) (f : (Fin n → ℝ) → ℝ) :
    psiF e f = (fun x => kappa (gLine f e (perp e x))) ⊔ Ff e f := by
  funext x; show max _ _ = max _ _; rw [slide_eq]
lemma psiF_convex (e : Edge n) {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) :
    ConvexOn ℝ univ (psiF e f) := by
  have hc := f_cont hf
  rw [psiF_eq]
  refine ConvexOn.sup ?_ ?_
  · refine cvx_inf (fun x ξ => max (gLine f e (perp e x) (ξ - 2)) (gLine f e (perp e x) (ξ + 2)))
      (Icc (-27) 27) (convex_Icc _ _) (fun y => ?_) (fun y ξ => le_max_of_le_left (hf.1 _)) ?_
    · have hg := gline_cont e hf (perp e y)
      exact isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) (by fun_prop)
    · intro y0 y1 ξ0 ξ1 a b ha hb hab
      have hm := hK_cv e hf (-2) y0 y1 ξ0 ξ1 a b ha hb hab
      have hp := hK_cv e hf 2 y0 y1 ξ0 ξ1 a b ha hb hab
      simp only [← sub_eq_add_neg] at hm
      refine max_le (hm.trans ?_) (hp.trans ?_)
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  · refine cvx_inf (fun x r => f (x + r • e.vecR)) (Icc (-1) 1) (convex_Icc _ _) (fun y => ?_)
      (fun y ξ => hf.1 _) ?_
    · exact isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) (by fun_prop)
    · intro y0 y1 ξ0 ξ1 a b ha hb hab
      have h := hf.2.1.2 (mem_univ (y0 + ξ0 • e.vecR)) (mem_univ (y1 + ξ1 • e.vecR)) ha hb hab
      have harg : a • y0 + b • y1 + (a * ξ0 + b * ξ1) • e.vecR =
          a • (y0 + ξ0 • e.vecR) + b • (y1 + ξ1 • e.vecR) := by
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      show f (a • y0 + b • y1 + (a * ξ0 + b * ξ1) • e.vecR) ≤ _
      rw [harg]; simpa [smul_eq_mul] using h
lemma psiF_nonneg (e : Edge n) {f : (Fin n → ℝ) → ℝ} (hf : IsCPlus f) (x : Fin n → ℝ) :
    0 ≤ psiF e f x := by
  refine le_max_of_le_left (Real.sInf_nonneg ?_)
  rintro _ ⟨ξ, _, rfl⟩; exact le_max_of_le_left (hf.1 _)
end A61
open A61 in
theorem solution {n : ℕ} (e : Edge n) (f : (Fin n → ℝ) → ℝ) (hf : IsCPlus f) :
    IsCPlus (psiF e f) ∧
    ∫ x, psiF e f x ∂gamma n ≤ ∫ x, f x ∂gamma n ∧
    ∀ x : Fin n → ℝ, ∃ q ∈ forced e x,
      q * f (x + e.vecR) + (1 - q) * f (x - e.vecR) ≤ psiF e f x := by
  have hc := f_cont hf
  have hcvx := psiF_convex e hf
  have hpc : Continuous (psiF e f) := continuousOn_univ.mp (hcvx.continuousOn isOpen_univ)
  have hnn := psiF_nonneg e hf
  have h62 : ∀ x : Fin n → ℝ, ∃ q ∈ forced e x,
      q * f (x + e.vecR) + (1 - q) * f (x - e.vecR) ≤ psiF e f x := by
    intro x
    set g := gLine f e (perp e x) with hgdef
    set z := ip x e.vecR with hz
    have hgc := gline_cont e hf (perp e x)
    obtain ⟨ξ, hξ, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Icc (-27 : ℝ) 27)
      (f := fun η => max (g (η - 2)) (g (η + 2))) (nonempty_Icc.2 (by norm_num)) (by fun_prop)
    obtain ⟨-, -, h3, h4, h5⟩ := allowed_move g (gline_nonneg e hf _) (gline_convex e hf _) ξ hξ hmin
    have hplus : g (z + 2) = f (x + e.vecR) := by
      rw [hgdef, hz, gline_shift]; norm_num
    have hminus : g (z - 2) = f (x - e.vecR) := by
      rw [hgdef, hz, sub_eq_add_neg, gline_shift]; norm_num [sub_eq_add_neg]
    have hpsi : psiF e f x = psi1 g z := rfl
    rw [hpsi, ← hplus, ← hminus]
    unfold forced
    split_ifs with ha hb
    · exact ⟨0, rfl, by simpa using h4 z ha⟩
    · exact ⟨1, rfl, by simpa using h5 z hb⟩
    · rcases h3 z with h | h
      · exact ⟨0, ⟨le_refl _, zero_le_one⟩, by simpa using h⟩
      · exact ⟨1, ⟨zero_le_one, le_refl _⟩, by simpa using h⟩
  have hlin : ∫⁻ x, ENNReal.ofReal (psiF e f x) ∂gamma n ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂gamma n := by
    rw [gamma_decomp e _ hpc.measurable.ennreal_ofReal, gamma_decomp e _ hc.measurable.ennreal_ofReal]
    refine lintegral_mono fun x => ?_
    have key : ∀ z : ℝ, psiF e f (perp e x + (z / 2) • e.vecR) = psi1 (gLine f e (perp e x)) z := by
      intro z
      simp only [psiF, perp_add_smul, ip_add_smul, ip_perp, perp_perp]
      congr 1; ring
    simp_rw [key]
    exact gaussian_transform _ (gline_nonneg e hf _) (gline_convex e hf _)
  have hf_fin : ∫⁻ x, ENNReal.ofReal (f x) ∂gamma n < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf.1)).1 hf.2.2.2
  have hint : Integrable (psiF e f) (gamma n) :=
    ⟨hpc.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2 (hlin.trans_lt hf_fin)⟩
  refine ⟨⟨hnn, hcvx, hint⟩, ?_, h62⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnn) hpc.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf.1) hc.aestronglyMeasurable]
  exact ENNReal.toReal_mono hf_fin.ne hlin
