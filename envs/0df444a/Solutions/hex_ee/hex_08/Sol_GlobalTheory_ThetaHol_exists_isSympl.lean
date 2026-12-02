-- Prove2me | solution 1 for GlobalTheory.ThetaHol.exists_isSympl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:11:52.741877+00:00
-- url     : https://prove2.me/submissions/a9d1b7c5-63ba-42e6-a8d2-95eae50adb6f

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_a0.hex_4f.Thm_GlobalTheory_ThetaHol_exists_sign
import Theorems.hex_e4.hex_74.Thm_GlobalTheory_ThetaHol_finrank_lattice
import Theorems.hex_67.hex_22.Thm_GlobalTheory_SemicharIndep_B_add_left
import Theorems.hex_89.hex_93.Thm_GlobalTheory_SemicharIndep_B_add_right
import Theorems.hex_f0.hex_ad.Thm_GlobalTheory_SemicharIndep_B_int
import Theorems.hex_6f.hex_4f.Thm_GlobalTheory_SemicharIndep_B_skew
import Theorems.hex_63.hex_c5.Thm_GlobalTheory_SemicharIndep_EFf_eq
import Theorems.hex_06.hex_6b.Thm_GlobalTheory_unimodular_symplectic_coordinates_and_lattice_rank
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
open SemicharIndep
namespace GlobalTheory.ThetaHol
theorem _root_.solution (X : DataX E r) :
    ∃ bas : (Fin (X.Ψ.card * r) ⊕ Fin (X.Ψ.card * r) → ℤ) ≃ₗ[ℤ] X.Λ, IsSympl X.toData bas := by
  obtain ⟨h1, h2, h3⟩ := finrank_lattice X.toData
  obtain ⟨σ, hσ, hE⟩ := exists_sign X.toData
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
  choose k hk using fun u v : X.Λ => B_int X u.2 v.2
  have hl (u u' v) : k (u + u') v = k u v + k u' v := by
    have := B_add_left X.toData u u' v
    rw [← Submodule.coe_add, hk, hk, hk] at this
    exact_mod_cast this
  have hr (u v v') : k u (v + v') = k u v + k u v' := by
    have := B_add_right X.toData u v v'
    rw [← Submodule.coe_add, hk, hk, hk] at this
    exact_mod_cast this
  have hsk (u v) : k u v = -k v u := by
    have := B_skew X.toData u v
    rw [hk, hk] at this
    exact_mod_cast this
  let β : LinearMap.BilinForm ℤ X.Λ :=
    (AddMonoidHom.mk' (fun u => (AddMonoidHom.mk' (fun v => -σ * k u v) fun v v' => by
      rw [hr, mul_add]).toIntLinearMap) fun u u' => by
        ext v
        change -σ * k (u + u') v = -σ * k u v + -σ * k u' v
        rw [hl, mul_add]).toIntLinearMap
  have hβ (u v) : β u v = -σ * k u v := rfl
  have hsurj : Function.Surjective β := by
    intro φ
    obtain ⟨u, hu, h⟩ := X.EF_perf (σ • φ).toAddMonoidHom
    refine ⟨⟨u, hu⟩, LinearMap.ext fun v => ?_⟩
    have h' := h v
    rw [EFf_eq, hk ⟨u, hu⟩ v] at h'
    have h'' : σ * φ v = -k ⟨u, hu⟩ v := by exact_mod_cast h'
    rw [hβ]
    linear_combination (-σ) * h'' + φ v * hσ2
  have hinj : Function.Injective β := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine (Module.forall_dual_apply_eq_zero_iff ℤ x).1 fun φ => ?_
    obtain ⟨u, rfl⟩ := hsurj φ
    have := LinearMap.congr_fun hx u
    rw [hβ, LinearMap.zero_apply] at this
    rw [hβ, hsk]
    linear_combination -this
  obtain ⟨bas, hbas⟩ := unimodular_symplectic_coordinates_and_lattice_rank.1 X.Λ β _
    ⟨hinj, hsurj⟩ (fun x => by
      have := hsk x x
      rw [hβ, show k x x = 0 by omega, mul_zero]) h3
  refine ⟨bas, fun a b => ?_⟩
  rw [hE, hk, ← hbas, hβ]
  push_cast
  ring
end GlobalTheory.ThetaHol
