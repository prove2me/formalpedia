-- Prove2me | solution 1 for CompanionTheory.CapEig.capelli_inequivalence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:06.119494+00:00
-- url     : https://prove2.me/submissions/91eda762-a9b3-473c-b823-92ff2416a3a6

import Definitions.hex_0a.hex_93.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_ZuckDualTOfZuckDual
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_5e.hex_c1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CapelliEigenvalues_HeckeMultiplication
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Theorems.hex_88.hex_86.Thm_CompanionTheory_CapEig_kfin_iff
import Theorems.hex_4a.hex_70.Thm_CompanionTheory_CapEig_eq_of_capelliPolynomial_eq
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply



set_option autoImplicit false
open Matrix PI.UpqRep Formalism.FourierDecayAlt MeasureTheory CompanionTheory.LimBd.Main CompanionTheory.LimBd.SchurHpk
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.CapEig
namespace CompanionTheory.CapEig
theorem _root_.solution : Inequiv := by
  intro hE k r ε ε' μ μ' H H' _ _ _ _ _ _ σ σ' hμ hμ' hσ hσ' hne
  rintro ⟨U, hU⟩
  apply hne
  obtain ⟨P, hP, hds⟩ := id hσ
  obtain ⟨S, hS, hSK, -, ⟨v, hvS, hv0, -⟩, -⟩ := hds.2.2.2.2.2.1
  have hv : IsKFinHpk (k := k) (r := r) σ v := (kfin_iff k r ε P H σ v hP).2 ⟨S, hS, hvS, hSK⟩
  have hv' : IsKFinHpk (k := k) (r := r) σ' (U v) := by
    obtain ⟨S₁, h1, h2, h3⟩ := hv
    refine ⟨S₁.map (U.toLinearEquiv : H →ₗ[ℂ] H'), inferInstance, Submodule.mem_map_of_mem h2, ?_⟩
    rintro g hg _ ⟨x, hx, rfl⟩
    exact ⟨σ g x, h3 g hg x hx, hU g hg.1 x⟩
  have c1 : IsCoef k r ε μ (fun g => ⟪v, σ g v⟫_ℂ) := ⟨H, _, _, inferInstance, σ, v, v, hμ, hσ, hv, hv, fun _ _ => rfl⟩
  have c2 : IsCoef k r ε' μ' (fun g => ⟪v, σ g v⟫_ℂ) :=
    ⟨H', _, _, inferInstance, σ', U v, U v, hμ', hσ', hv', hv', fun g hg => by
      rw [← hU g hg v, U.inner_map_map]⟩
  have h1G : (1 : B.Mat k r) ∈ B.GV k r := by
    show (1 : B.Mat k r)ᴴ * _ * 1 = _
    simp
  have hσ1 : σ 1 = 1 := (isURepOn_of_ds hσ).1.1
  refine eq_of_capelliPolynomial_eq hμ.1 hμ'.1 fun Y => ?_
  have e1 := hE k r ε μ _ ℂ ℂ 1 c1 Y 1 h1G
  have e2 := hE k r ε' μ' _ ℂ ℂ 1 c2 Y 1 h1G
  rw [e1] at e2
  have e3 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) e2
  simp only [hσ1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, mul_one] at e3
  exact mul_right_cancel₀ (inner_self_ne_zero.2 hv0) e3
end CompanionTheory.CapEig
