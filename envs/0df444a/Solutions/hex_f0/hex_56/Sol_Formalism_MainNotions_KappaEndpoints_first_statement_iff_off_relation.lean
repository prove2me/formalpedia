-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.first_statement_iff_off_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:20:03.455422+00:00
-- url     : https://prove2.me/submissions/77e6ce76-101f-4636-ac8d-4fe05366502c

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
import Theorems.hex_c8.hex_05.Thm_Formalism_MainNotions_KappaEndpoints_normal_form_of_identity_cell
import Theorems.hex_15.hex_f6.Thm_Formalism_MainNotions_KappaEndpoints_off_diagonal_amplitude_zero
import Theorems.hex_e1.hex_11.Thm_Formalism_MainNotions_KappaEndpoints_amplitude_scalar_on_diagonal
import Theorems.hex_a1.hex_44.Thm_Formalism_MainNotions_BridgeLemma_data_T_ne_g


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
variable (large₂ : SizeData₂ D) (C' Cl Cg cb Cu cT CT C0 : ℝ)
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution :
    LatticeIndexAndWeightTheory.Conclusion1 D large₂ X C' Cl Cg cb Cu cT CT C0 ↔ (LatticeIndexAndWeightTheory.Hyp D large₂ C' Cl Cg cb Cu cT CT C0 → RelevantZeroTermsVanish D) := by
  constructor
  · intro h hH u u' huu t hr hG
    exact ((h hH).2.1 u u' t huu hr hG).1
  · intro h hH
    have hTg := data_T_ne_g hH.1.2.1
    exact ⟨fun u u' t ht => normal_form_of_identity_cell X hTg t ht,
      fun u u' t huu hr hG => ⟨h hH u u' huu t hr hG, fun hA => off_diagonal_amplitude_zero X hA huu t hr hG⟩,
      fun hA u t ht => amplitude_scalar_on_diagonal X hTg hA t ht⟩
end Formalism.MainNotions.KappaEndpoints
