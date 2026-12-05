-- Prove2me | solution 1 for FiniteEnergyPlane.exists_isCompatibleXiStructure_xiCoordC_eq
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T23:30:18.126472+00:00
-- url     : https://prove2.me/submissions/c77663d0-9996-4b7b-87b4-fb56b6688c17

import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Theorems.hex_6c.hex_9f.Thm_FiniteEnergyPlane_contDiff_smul_of_tsupport_subset
import Theorems.hex_e9.hex_3d.Thm_FiniteEnergyPlane_xiFrame_contDiffOn_isInXi_omega0_eq_one
import Theorems.hex_a9.hex_49.Thm_FiniteEnergyPlane_eq_xiCoordC_smul_xiFrame
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension



/-! Linear algebra of Hryniewicz's global frame `Z₁, Z₂` of `ξ` (copied from the
`exists_prime_periodicOrbit_cover` solution, renamed `r26_*`). -/

namespace HryniewiczCriterion

open scoped ContDiff

lemma r26_clm_apply_eq_sum (L : R4 →L[ℝ] ℝ) (v : R4) :
    L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) +
      v 2 * L (Pi.single 2 1) + v 3 * L (Pi.single 3 1) := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : R4) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_smul, Fin.sum_univ_four, smul_eq_mul]

lemma r26_omega0_X_right (H : R4 → ℝ) (y p : R4) :
    omega0 p (hamiltonianVectorField H y) = fderiv ℝ H y p := by
  rw [r26_clm_apply_eq_sum (fderiv ℝ H y) p]
  simp [omega0, hamiltonianVectorField, partialDeriv]

lemma r26_omega0_antisymm (u v : R4) : omega0 u v = -omega0 v u := by
  simp [omega0]; ring

lemma r26_omega0_self (u : R4) : omega0 u u = 0 := by
  simp [omega0]; ring

lemma r26_omega0_lin_right (u a b c d : R4) (p q r s : ℝ) :
    omega0 u (p • a + q • b + r • c + s • d) =
      p * omega0 u a + q * omega0 u b + r * omega0 u c + s * omega0 u d := by
  simp [omega0]; ring

lemma r26_omega0_lin_left (u a b : R4) (p q : ℝ) :
    omega0 (p • a + q • b) u = p * omega0 a u + q * omega0 b u := by
  simp [omega0]; ring

lemma r26_omega0_lin_right2 (u a b : R4) (p q : ℝ) :
    omega0 u (p • a + q • b) = p * omega0 u a + q * omega0 u b := by
  simp [omega0]; ring

lemma r26_omega0_smul_left (u v : R4) (p : ℝ) : omega0 (p • u) v = p * omega0 u v := by
  simp [omega0]; ring

lemma r26_omega0_smul_right (u v : R4) (p : ℝ) : omega0 u (p • v) = p * omega0 u v := by
  simp [omega0]; ring

lemma r26_eq_frame_of_omega0 (Z₁ Z₂ a b v : R4) (h12 : omega0 Z₁ Z₂ = 1)
    (h1a : omega0 Z₁ a = 0) (h1b : omega0 Z₁ b = 0) (h2a : omega0 Z₂ a = 0)
    (h2b : omega0 Z₂ b = 0) (hab : omega0 a b ≠ 0)
    (hva : omega0 v a = 0) (hvb : omega0 v b = 0) :
    v = omega0 v Z₂ • Z₁ + omega0 Z₁ v • Z₂ := by
  set w : Fin 4 → R4 := ![Z₁, Z₂, a, b] with hw
  have hli : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    replace hg : g 0 • Z₁ + g 1 • Z₂ + g 2 • a + g 3 • b = 0 := by
      simpa [Fin.sum_univ_four, hw] using hg
    have e1 := congrArg (omega0 Z₁) hg
    have e2 := congrArg (omega0 Z₂) hg
    have e3 := congrArg (omega0 a) hg
    have e4 := congrArg (omega0 b) hg
    rw [r26_omega0_lin_right] at e1 e2 e3 e4
    have z : ∀ u : R4, omega0 u 0 = 0 := fun u => by simp [omega0]
    rw [z] at e1 e2 e3 e4
    rw [r26_omega0_self, h12, h1a, h1b] at e1
    rw [r26_omega0_antisymm Z₂ Z₁, h12, r26_omega0_self, h2a, h2b] at e2
    rw [r26_omega0_antisymm a Z₁, r26_omega0_antisymm a Z₂, h1a, h2a, r26_omega0_self] at e3
    rw [r26_omega0_antisymm b Z₁, r26_omega0_antisymm b Z₂, r26_omega0_antisymm b a, h1b, h2b,
      r26_omega0_self] at e4
    have g1 : g 1 = 0 := by linarith
    have g0 : g 0 = 0 := by linarith
    have g3 : g 3 = 0 := by
      have : g 3 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    have g2 : g 2 = 0 := by
      have : g 2 * omega0 a b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right hab
    intro i; fin_cases i <;> assumption
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hv : v ∈ Submodule.span ℝ (Set.range w) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  replace hc : c 0 • Z₁ + c 1 • Z₂ + c 2 • a + c 3 • b = v := by
    simpa [Fin.sum_univ_four, hw] using hc
  have ea : omega0 v a = c 0 * omega0 Z₁ a + c 1 * omega0 Z₂ a + c 2 * omega0 a a +
      c 3 * omega0 b a := by
    rw [← hc, r26_omega0_antisymm, r26_omega0_lin_right]
    rw [r26_omega0_antisymm a Z₁, r26_omega0_antisymm a Z₂, r26_omega0_antisymm a b,
      r26_omega0_self]; ring
  have eb : omega0 v b = c 0 * omega0 Z₁ b + c 1 * omega0 Z₂ b + c 2 * omega0 a b +
      c 3 * omega0 b b := by
    rw [← hc, r26_omega0_antisymm, r26_omega0_lin_right]
    rw [r26_omega0_antisymm b Z₁, r26_omega0_antisymm b Z₂, r26_omega0_antisymm b a,
      r26_omega0_self]; ring
  rw [h1a, h2a, r26_omega0_self, r26_omega0_antisymm b a, hva] at ea
  rw [h1b, h2b, r26_omega0_self, hvb] at eb
  have c3 : c 3 = 0 := by
    have : c 3 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have c2 : c 2 = 0 := by
    have : c 2 * omega0 a b = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hab
  have hv2 : v = c 0 • Z₁ + c 1 • Z₂ := by rw [← hc, c2, c3]; simp
  have k0 : omega0 v Z₂ = c 0 := by
    rw [hv2, r26_omega0_lin_left, r26_omega0_self, h12]; ring
  have k1 : omega0 Z₁ v = c 1 := by
    rw [hv2, r26_omega0_antisymm, r26_omega0_lin_left, r26_omega0_self,
      r26_omega0_antisymm Z₂ Z₁, h12]; ring
  rw [k0, k1]; exact hv2

variable {H : R4 → ℝ}

lemma r26_ne_zero_of_dH_pos {y : R4} (hy : 0 < fderiv ℝ H y y) : y ≠ 0 := by
  rintro rfl; simp at hy

lemma r26_dot4_pos {y : R4} (hy : y ≠ 0) : 0 < dot4 y y := by
  by_contra h
  push_neg at h
  apply hy
  have hs : ∀ i, y i * y i = 0 := by
    intro i
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ y j * y j := fun j _ => mul_self_nonneg _
    have hsum : ∑ j, y j * y j = 0 := le_antisymm h (Finset.sum_nonneg hnn)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum i (Finset.mem_univ _)
  ext i; simpa using hs i

lemma r26_euclidNorm_sq (y : R4) : euclidNorm y * euclidNorm y = dot4 y y := by
  have : 0 ≤ dot4 y y := Finset.sum_nonneg fun j _ => mul_self_nonneg (y j)
  exact Real.mul_self_sqrt this

lemma r26_dH_xiFrameRaw {y : R4} (hy : 0 < fderiv ℝ H y y) (Q : R4 → R4) :
    fderiv ℝ H y (xiFrameRaw H Q y) = 0 := by
  simp only [xiFrameRaw, map_sub, map_smul, smul_eq_mul]
  field_simp; ring

lemma r26_omega0_xiFrameRaw_self (Q : R4 → R4) (hQ : ∀ y, omega0 y (Q y) = 0) (y : R4) :
    omega0 y (xiFrameRaw H Q y) = 0 := by
  have := hQ y
  simp only [xiFrameRaw, omega0] at this ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination this

lemma r26_omega0_quatQ1 (y : R4) : omega0 y (quatQ1 y) = 0 := by
  simp [omega0, quatQ1]; ring

lemma r26_omega0_quatQ2 (y : R4) : omega0 y (quatQ2 y) = 0 := by
  simp [omega0, quatQ2]; ring

lemma r26_omega0_raw21 (y : R4) :
    omega0 (xiFrameRaw H quatQ2 y) (xiFrameRaw H quatQ1 y) = dot4 y y := by
  simp [xiFrameRaw, omega0, quatQ1, quatQ2, dot4, Fin.sum_univ_four]; ring

lemma r26_omega0_xiFrame12 {y : R4} (hy : 0 < fderiv ℝ H y y) :
    omega0 (xiFrame1 H y) (xiFrame2 H y) = 1 := by
  have hpos := r26_dot4_pos (r26_ne_zero_of_dH_pos hy)
  have hn := r26_euclidNorm_sq y
  have hne : euclidNorm y ≠ 0 := by
    intro h; rw [h] at hn; linarith
  rw [xiFrame1, xiFrame2, r26_omega0_smul_left, r26_omega0_smul_right, r26_omega0_raw21, ← hn]
  field_simp

/-- `ω₀(y, Zᵢ) = 0`. -/
lemma r26_omega0_y_xiFrame (Q : R4 → R4) (hQ : ∀ y, omega0 y (Q y) = 0) (y : R4) :
    omega0 y ((euclidNorm y)⁻¹ • xiFrameRaw H Q y) = 0 := by
  rw [r26_omega0_smul_right, r26_omega0_xiFrameRaw_self Q hQ y, mul_zero]

/-- `dH(Zᵢ) = 0`. -/
lemma r26_dH_xiFrame {y : R4} (hy : 0 < fderiv ℝ H y y) (Q : R4 → R4) :
    fderiv ℝ H y ((euclidNorm y)⁻¹ • xiFrameRaw H Q y) = 0 := by
  rw [map_smul, r26_dH_xiFrameRaw hy, smul_zero]

lemma r26_cd_omega0 {p q : ℝ → R4} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun τ => omega0 (p τ) (q τ)) := by
  have h := fun i => contDiff_pi.1 hp i
  have k := fun i => contDiff_pi.1 hq i
  simp only [omega0]
  exact ((((h 0).mul (k 1)).sub ((h 1).mul (k 0))).add ((h 2).mul (k 3))).sub
    ((h 3).mul (k 2))

lemma r26_cd_dH (hH : ContDiff ℝ ∞ H) {c v : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun τ => fderiv ℝ H (c τ) (v τ)) :=
  ((hH.fderiv_right le_rfl).comp hc).clm_apply hv

lemma r26_cd_quatQ1 {c : ℝ → R4} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun τ => quatQ1 (c τ)) := by
  have h := fun i => contDiff_pi.1 hc i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [quatQ1] <;> first | exact h _ | exact (h _).neg

lemma r26_cd_quatQ2 {c : ℝ → R4} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (fun τ => quatQ2 (c τ)) := by
  have h := fun i => contDiff_pi.1 hc i
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp [quatQ2] <;> first | exact h _ | exact (h _).neg

lemma r26_cd_xiFrame (hH : ContDiff ℝ ∞ H) {c : ℝ → R4} (hc : ContDiff ℝ ∞ c)
    (hpos : ∀ τ, 0 < fderiv ℝ H (c τ) (c τ)) (Q : R4 → R4)
    (hQ : ContDiff ℝ ∞ (fun τ => Q (c τ))) :
    ContDiff ℝ ∞ (fun τ => (euclidNorm (c τ))⁻¹ • xiFrameRaw H Q (c τ)) := by
  have hraw : ContDiff ℝ ∞ (fun τ => xiFrameRaw H Q (c τ)) :=
    hQ.sub (((r26_cd_dH hH hc hQ).div (r26_cd_dH hH hc hc) fun τ => (hpos τ).ne').smul hc)
  have hdot : ContDiff ℝ ∞ (fun τ => dot4 (c τ) (c τ)) := by
    have h := fun i => contDiff_pi.1 hc i
    simp only [dot4, Fin.sum_univ_four]
    exact ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2))).add
      ((h 3).mul (h 3))
  have hdne : ∀ τ, dot4 (c τ) (c τ) ≠ 0 := fun τ =>
    (r26_dot4_pos (r26_ne_zero_of_dH_pos (hpos τ))).ne'
  have hnorm : ContDiff ℝ ∞ (fun τ => euclidNorm (c τ)) := hdot.sqrt hdne
  have hnne : ∀ τ, euclidNorm (c τ) ≠ 0 := fun τ h => by
    have := r26_euclidNorm_sq (c τ); rw [h] at this; exact hdne τ (by linarith)
  exact (hnorm.inv hnne).smul hraw

end HryniewiczCriterion

/-! Plumbing for the `LJE_*` modules: `ω₀` on `V 1` in coordinates. -/

namespace FiniteEnergyPlane

lemma lje_omega0_eq (u v : V 1) : omega0 u v = HryniewiczCriterion.omega0 u v := by
  simp [omega0, HryniewiczCriterion.omega0, dot, j0, Fin.sum_univ_four]; ring

lemma lje_omega0_hamVF (H : V 1 → ℝ) (x p : V 1) :
    HryniewiczCriterion.omega0 p (hamVF H x) = fderiv ℝ H x p := by
  rw [HryniewiczCriterion.r26_clm_apply_eq_sum (fderiv ℝ H x) p]
  simp [HryniewiczCriterion.omega0, hamVF, j0, grad]

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open Topology Filter Set
open scoped ContDiff Manifold

/-- `Z₁` on `V 1`. -/
noncomputable def lje_Z1 (H : V 1 → ℝ) (y : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame1 (fun z => H (ofR4 z)) (toR4 y))

/-- `Z₂` on `V 1`. -/
noncomputable def lje_Z2 (H : V 1 → ℝ) (y : V 1) : V 1 :=
  ofR4 (HryniewiczCriterion.xiFrame2 (fun z => H (ofR4 z)) (toR4 y))

lemma lje_xiCoordC (H : V 1 → ℝ) (x v : V 1) :
    xiCoordC H x v = ⟨omega0 v (lje_Z2 H x), omega0 (lje_Z1 H x) v⟩ := by
  simp only [xiCoordC, HryniewiczCriterion.xiCoords, lje_omega0_eq, lje_Z1, lje_Z2]
  rfl

/-- `v ↦ ω₀(a, v)`. -/
noncomputable def lje_omL (a : V 1) : V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => omega0 a v
      map_add' := fun u v => by
        simp only [lje_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
      map_smul' := fun c v => by
        simp only [lje_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }

/-- `v ↦ ω₀(v, b)`. -/
noncomputable def lje_omR (b : V 1) : V 1 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => omega0 v b
      map_add' := fun u v => by
        simp only [lje_omega0_eq, HryniewiczCriterion.omega0, Pi.add_apply]; ring
      map_smul' := fun c v => by
        simp only [lje_omega0_eq, HryniewiczCriterion.omega0, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }

@[simp] lemma lje_omL_apply (a v : V 1) : lje_omL a v = omega0 a v := rfl
@[simp] lemma lje_omR_apply (b v : V 1) : lje_omR b v = omega0 v b := rfl

/-- The model structure: `v ↦ (σp - (1+σ²)q/ρ) Z₁ + (ρp - σq) Z₂` with `p = ω(v, Z₂)`,
`q = ω(Z₁, v)`. -/
noncomputable def lje_K (Z₁ Z₂ : V 1) (σ ρ : ℝ) : V 1 →L[ℝ] V 1 :=
  (σ • lje_omR Z₂ - ((1 + σ ^ 2) / ρ) • lje_omL Z₁).smulRight Z₁ +
    (ρ • lje_omR Z₂ - σ • lje_omL Z₁).smulRight Z₂

lemma lje_K_apply (Z₁ Z₂ : V 1) (σ ρ : ℝ) (v : V 1) :
    lje_K Z₁ Z₂ σ ρ v = (σ * omega0 v Z₂ - (1 + σ ^ 2) / ρ * omega0 Z₁ v) • Z₁ +
      (ρ * omega0 v Z₂ - σ * omega0 Z₁ v) • Z₂ := by
  simp [lje_K]

/-! ### Two-dimensional algebra -/

lemma lje_om_comb (Z₁ Z₂ : V 1) (h12 : omega0 Z₁ Z₂ = 1) (a b c d : ℝ) :
    omega0 (a • Z₁ + b • Z₂) (c • Z₁ + d • Z₂) = a * d - b * c := by
  rw [lje_omega0_eq] at h12 ⊢
  rw [HryniewiczCriterion.r26_omega0_lin_left, HryniewiczCriterion.r26_omega0_lin_right2,
    HryniewiczCriterion.r26_omega0_lin_right2, HryniewiczCriterion.r26_omega0_self,
    HryniewiczCriterion.r26_omega0_self, HryniewiczCriterion.r26_omega0_antisymm Z₂ Z₁, h12]
  ring

lemma lje_isInXi_comb {H : V 1 → ℝ} {x a b : V 1} (ha : IsInXi H x a) (hb : IsInXi H x b)
    (α β : ℝ) : IsInXi H x (α • a + β • b) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨?_, ?_⟩
  · unfold liouville at ha1 hb1 ⊢
    rw [lje_omega0_eq] at ha1 hb1 ⊢
    rw [HryniewiczCriterion.r26_omega0_lin_right2]
    have h1 : HryniewiczCriterion.omega0 x a = 0 := by linarith
    have h2 : HryniewiczCriterion.omega0 x b = 0 := by linarith
    rw [h1, h2]; ring
  · rw [map_add, map_smul, map_smul, ha2, hb2]; simp

section frame

variable {H : V 1 → ℝ} (hH : IsStrictlyStarShapedLevel H)

include hH in
lemma lje_frame_at {x : V 1} (hx : x ∈ energySurface H) :
    IsInXi H x (lje_Z1 H x) ∧ IsInXi H x (lje_Z2 H x) ∧ omega0 (lje_Z1 H x) (lje_Z2 H x) = 1 :=
  (xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1).2.2 x (hH.2.2 x hx)

include hH in
lemma lje_decomp {x v : V 1} (hx : x ∈ energySurface H) (hv : IsInXi H x v) :
    v = omega0 v (lje_Z2 H x) • lje_Z1 H x + omega0 (lje_Z1 H x) v • lje_Z2 H x := by
  have := eq_xiCoordC_smul_xiFrame H hH hx hv
  rw [lje_xiCoordC] at this
  exact this

end frame

theorem exists_isCompatibleXiStructure_xiCoordC_eq_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (τ : V 1 → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (him : ∀ y, 0 < (τ y).im) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        xiCoordC H x (J x v) =
          ⟨(τ x).re * (xiCoordC H x v).re -
              (1 + (τ x).re ^ 2) / (τ x).im * (xiCoordC H x v).im,
            (τ x).im * (xiCoordC H x v).re - (τ x).re * (xiCoordC H x v).im⟩ := by
  set Ω : Set (V 1) := {y | 0 < fderiv ℝ H y y} with hΩ
  have hN : ContDiff ℝ ∞ (fun y : V 1 => fderiv ℝ H y y) :=
    (hH.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hΩo : IsOpen Ω := isOpen_lt continuous_const hN.continuous
  obtain ⟨hZ1, hZ2, -⟩ := xiFrame_contDiffOn_isInXi_omega0_eq_one H hH.1
  change ContDiffOn ℝ ∞ (lje_Z1 H) Ω at hZ1
  change ContDiffOn ℝ ∞ (lje_Z2 H) Ω at hZ2
  -- the model field
  set K : V 1 → V 1 →L[ℝ] V 1 :=
    fun y => lje_K (lje_Z1 H y) (lje_Z2 H y) (τ y).re (τ y).im with hKdef
  have hσ : ContDiff ℝ ∞ (fun y => (τ y).re) := Complex.reCLM.contDiff.comp hτ
  have hρ : ContDiff ℝ ∞ (fun y => (τ y).im) := Complex.imCLM.contDiff.comp hτ
  have hom : ∀ {f g : V 1 → V 1}, ContDiffOn ℝ ∞ f Ω → ContDiffOn ℝ ∞ g Ω →
      ContDiffOn ℝ ∞ (fun y => omega0 (f y) (g y)) Ω := by
    intro f g hf hg
    have hfi := fun i => contDiffOn_pi.1 hf i
    have hgi := fun i => contDiffOn_pi.1 hg i
    simp only [lje_omega0_eq, HryniewiczCriterion.omega0]
    exact ((((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).add ((hfi 2).mul (hgi 3))).sub
      ((hfi 3).mul (hgi 2))
  have hK : ContDiffOn ℝ ∞ K Ω := by
    refine contDiffOn_clm_apply.2 fun v => ?_
    simp only [hKdef, lje_K_apply]
    have h1 := hom (f := fun _ => v) contDiffOn_const hZ2
    have h2 := hom (g := fun _ => v) hZ1 contDiffOn_const
    have hq : ContDiffOn ℝ ∞ (fun y => (1 + (τ y).re ^ 2) / (τ y).im) Ω :=
      ((contDiffOn_const.add (hσ.contDiffOn.pow 2)).div hρ.contDiffOn
        fun y _ => (him y).ne')
    exact (((hσ.contDiffOn.mul h1).sub (hq.mul h2)).smul hZ1).add
      (((hρ.contDiffOn.mul h1).sub (hσ.contDiffOn.mul h2)).smul hZ2)
  -- the cutoff
  have hsc : IsClosed {y : V 1 | fderiv ℝ H y y ≤ 0} := isClosed_le hN.continuous continuous_const
  have hSc : IsClosed (energySurface H) := isClosed_eq hH.1.continuous continuous_const
  have hdisj : Disjoint {y : V 1 | fderiv ℝ H y y ≤ 0} (energySurface H) := by
    rw [Set.disjoint_left]
    intro y hy hyS
    exact absurd (hH.2.2 y hyS) (not_lt.2 (show fderiv ℝ H y y ≤ 0 from hy))
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V 1) hsc hSc
    hdisj (n := ⊤)
  have hψ : ContDiff ℝ ∞ (ψ : V 1 → ℝ) := contMDiff_iff_contDiff.1 ψ.contMDiff
  have hψΩ : tsupport (ψ : V 1 → ℝ) ⊆ Ω := by
    intro y hy
    by_contra hyΩ
    have hys : y ∈ {y : V 1 | fderiv ℝ H y y ≤ 0} :=
      not_lt.1 (show ¬ (0 < fderiv ℝ H y y) from hyΩ)
    exact (notMem_tsupport_iff_eventuallyEq.2 (hψ0.filter_mono (nhds_le_nhdsSet hys))) hy
  have hψS : ∀ x ∈ energySurface H, ψ x = 1 := fun x hx => hψ1.self_of_nhdsSet x hx
  have hJS : ∀ x ∈ energySurface H, ∀ v, (ψ x • K x) v =
      ((τ x).re * omega0 v (lje_Z2 H x) - (1 + (τ x).re ^ 2) / (τ x).im *
        omega0 (lje_Z1 H x) v) • lje_Z1 H x +
      ((τ x).im * omega0 v (lje_Z2 H x) - (τ x).re * omega0 (lje_Z1 H x) v) • lje_Z2 H x := by
    intro x hx v
    rw [hψS x hx, one_smul, hKdef]
    exact lje_K_apply _ _ _ _ v
  refine ⟨fun y => (ψ y) • K y, ⟨?_, ?_⟩, ?_⟩
  · exact contDiff_smul_of_tsupport_subset hΩo hψ hψΩ hK
  · intro x hx v w hv hw
    obtain ⟨hZ1x, hZ2x, h12⟩ := lje_frame_at hH hx
    have hρx := him x
    simp only [hJS x hx]
    set σ := (τ x).re
    set ρ := (τ x).im
    set Z₁ := lje_Z1 H x
    set Z₂ := lje_Z2 H x
    have co : ∀ a b : ℝ, omega0 (a • Z₁ + b • Z₂) Z₂ = a ∧ omega0 Z₁ (a • Z₁ + b • Z₂) = b := by
      intro a b
      constructor
      · have := lje_om_comb Z₁ Z₂ h12 a b 0 1; simpa using this
      · have := lje_om_comb Z₁ Z₂ h12 1 0 a b; simpa using this
    have hvd := lje_decomp hH hx hv
    have hwd := lje_decomp hH hx hw
    set p := omega0 v Z₂
    set q := omega0 Z₁ v
    refine ⟨lje_isInXi_comb hZ1x hZ2x _ _, ?_, ?_, ?_⟩
    · rw [(co _ _).1, (co _ _).2]
      have e1 : σ * (σ * p - (1 + σ ^ 2) / ρ * q) - (1 + σ ^ 2) / ρ * (ρ * p - σ * q) = -p := by
        field_simp; ring
      have e2 : ρ * (σ * p - (1 + σ ^ 2) / ρ * q) - σ * (ρ * p - σ * q) = -q := by
        field_simp; ring
      rw [e1, e2]
      conv_rhs => rw [hvd]
      rw [neg_smul, neg_smul, neg_add]
    · intro hv0
      have hpq : p ≠ 0 ∨ q ≠ 0 := by
        by_contra h
        push_neg at h
        apply hv0
        rw [hvd, h.1, h.2]; simp
      rw [hvd, lje_om_comb Z₁ Z₂ h12]
      have key : p * (ρ * p - σ * q) - q * (σ * p - (1 + σ ^ 2) / ρ * q) =
          ((ρ * p - σ * q) ^ 2 + q ^ 2) / ρ := by field_simp; ring
      rw [key]
      have hpos : 0 < (ρ * p - σ * q) ^ 2 + q ^ 2 := by
        rcases hpq with h | h
        · by_cases hq0 : q = 0
          · have h' : ρ * p ≠ 0 := mul_ne_zero hρx.ne' h
            have := lt_of_le_of_ne (sq_nonneg (ρ * p)) (Ne.symm (pow_ne_zero 2 h'))
            rw [hq0]; simpa using this
          · have := lt_of_le_of_ne (sq_nonneg q) (Ne.symm (pow_ne_zero 2 hq0))
            nlinarith [sq_nonneg (ρ * p - σ * q)]
        · have := lt_of_le_of_ne (sq_nonneg q) (Ne.symm (pow_ne_zero 2 h))
          nlinarith [sq_nonneg (ρ * p - σ * q)]
      exact div_pos hpos hρx
    · rw [lje_om_comb Z₁ Z₂ h12]
      conv_rhs => rw [hvd, hwd]
      rw [lje_om_comb Z₁ Z₂ h12]
      field_simp; ring
  · intro x hx v hv
    obtain ⟨-, -, h12⟩ := lje_frame_at hH hx
    show xiCoordC H x ((ψ x • K x) v) = _
    rw [hJS x hx, lje_xiCoordC, lje_xiCoordC]
    have co : ∀ a b : ℝ, omega0 (a • lje_Z1 H x + b • lje_Z2 H x) (lje_Z2 H x) = a ∧
        omega0 (lje_Z1 H x) (a • lje_Z1 H x + b • lje_Z2 H x) = b := by
      intro a b
      constructor
      · have := lje_om_comb _ _ h12 a b 0 1; simpa using this
      · have := lje_om_comb _ _ h12 1 0 a b; simpa using this
    rw [(co _ _).1, (co _ _).2]

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped ContDiff

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (τ : V 1 → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (him : ∀ y, 0 < (τ y).im) :
    ∃ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J ∧
      ∀ x ∈ energySurface H, ∀ v : V 1, IsInXi H x v →
        xiCoordC H x (J x v) =
          ⟨(τ x).re * (xiCoordC H x v).re -
              (1 + (τ x).re ^ 2) / (τ x).im * (xiCoordC H x v).im,
            (τ x).im * (xiCoordC H x v).re - (τ x).re * (xiCoordC H x v).im⟩ :=
  exists_isCompatibleXiStructure_xiCoordC_eq_aux H hH τ hτ him
