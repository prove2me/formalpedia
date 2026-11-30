-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.tj_schur_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:27:32.370263+00:00
-- url     : https://prove2.me/submissions/58ee571f-d1d6-4be0-a241-8377a5d65021

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma Formalism.MainNotions.LatticeGluingRadicals
variable {G : Type} [Group G] (Sg : Subgroup G)
variable {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup B] [NormedSpace ℂ B]
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (ρ : G → A →L[ℂ] A) (ρ' : G → B →L[ℂ] B) (hone : ρ' 1 = ContinuousLinearMap.id ℂ B)
    (hmul : ∀ h ∈ Sg, ∀ h' ∈ Sg, ρ' (h * h') = (ρ' h).comp (ρ' h'))
    (hno : ∀ P : B →L[ℂ] A, (∀ h ∈ Sg, (ρ h).comp P = P.comp (ρ' h)) → P = 0)
    (J : B →L[ℂ] A) (θ : G) (hθ : θ ∈ Sg) (hcov : ∀ h ∈ Sg, (ρ h).comp J = J.comp (ρ' (θ⁻¹ * h * θ))) : J = 0 := by
  have hθ' : θ⁻¹ ∈ Sg := Sg.inv_mem hθ
  have hP : J.comp (ρ' θ⁻¹) = 0 := by
    apply hno
    intro h hh
    rw [← ContinuousLinearMap.comp_assoc, hcov h hh, ContinuousLinearMap.comp_assoc,
      ← hmul _ (Sg.mul_mem (Sg.mul_mem hθ' hh) hθ) _ hθ', ContinuousLinearMap.comp_assoc, ← hmul _ hθ' _ hh]
    congr 2
    group
  have h1 : J = (J.comp (ρ' θ⁻¹)).comp (ρ' θ) := by
    rw [ContinuousLinearMap.comp_assoc, ← hmul _ hθ' _ hθ, inv_mul_cancel, hone, ContinuousLinearMap.comp_id]
  rw [h1, hP, ContinuousLinearMap.zero_comp]
end Formalism.MainNotions.KappaEndpoints
