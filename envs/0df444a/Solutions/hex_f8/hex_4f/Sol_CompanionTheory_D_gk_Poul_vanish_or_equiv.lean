-- Prove2me | solution 1 for CompanionTheory.D.gk.Poul.vanish_or_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:27:54.320132+00:00
-- url     : https://prove2.me/submissions/0b0a68ad-e333-4ae1-a539-385cd28f4462

import Definitions.hex_02.hex_71.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_ExistsIsBump
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_8c.hex_c4.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_SchurOrthogonality_SchurH
import Definitions.hex_b0.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Unimod
import Definitions.hex_b2.hex_a5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_HpkMulMulHpkApply
import Definitions.hex_7d.hex_13.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeries__Poulsen_b54a5a55a6942064
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Theorems.hex_e8.hex_f7.Thm_CompanionTheory_D_gk_Poul_exists_op
import Theorems.hex_34.hex_4a.Thm_CompanionTheory_D_gk_Poul_IsInv_exists_op
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_93.hex_c4.Thm_CompanionTheory_LimBd_SchurHpk_exists_iota_eq
import Theorems.hex_d4.hex_ea.Thm_CompanionTheory_LimBd_SchurHpk_isIrredOn_of_ds
import Theorems.hex_a0.hex_5b.Thm_CompanionTheory_LimBd_SchurHpk_isURepOn_of_ds
import Theorems.hex_f4.hex_71.Thm_CompanionTheory_LimBd_SchurHpk_toURep_irred
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_63.hex_a4.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsIrreducible_isEquivalent_of_mem_intertwiners
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply



set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.Poul
open PI PI.UpqRep CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.admitted CompanionTheory.LimBd
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.Poul
theorem _root_.solution {ε ε' : Fin (2 * r + k + 1) → Bool} {mu mu' : Fin (2 * r + k + 1) → ℝ} {R R' : BranchingSupport.Rep k r}
    (hR : R.IsDS ε mu) (hR' : R'.IsDS ε' mu') {B : R.H → R'.H → ℂ} (hB : BranchingSupport.IsInvForm R R' B) :
    (∀ x ∈ R.sm, ∀ y ∈ R'.sm, B x y = 0) ∨
      ∃ U : R.H ≃ₗᵢ[ℂ] R'.H, ∀ g ∈ BranchingSupport.GG k r, ∀ x, U (R.σ g x) = R'.σ g (U x) := by
  obtain ⟨T, hT, hTB⟩ := exists_op hR hR' hB
  by_cases h0 : T = 0
  · exact Or.inl fun x hx y hy => by rw [hTB x hx y hy, h0]; simp
  right
  obtain ⟨P, hP, hDS⟩ := id hR.2
  obtain ⟨P', -, hDS'⟩ := id hR'.2
  have := hDS.2.1
  have := hDS'.2.1
  obtain ⟨e⟩ := ((SchurHpk.toURep_irred hP.1 R'.σ (SchurHpk.isURepOn_of_ds hR'.2) (SchurHpk.isIrredOn_of_ds hR'.2)).isEquivalent_of_mem_intertwiners
    (SchurHpk.toURep_irred hP.1 R.σ (SchurHpk.isURepOn_of_ds hR.2) (SchurHpk.isIrredOn_of_ds hR.2)) (T := T)
    (fun g v => hT _ (SchurHpk.iota_mem hP.1 g) v) h0).symm
  refine ⟨e.toLinearIsometryEquiv, fun g hg x => ?_⟩
  obtain ⟨a, rfl⟩ := SchurHpk.exists_iota_eq hP.1 hg
  exact e.map_apply' a x
end CompanionTheory.D.gk.Poul
