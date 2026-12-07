-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhittakerGL2Bound.rad_integrableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:12.92624+00:00
-- url     : https://prove2.me/submissions/d4b2c8e0-9edd-4b23-8f41-b46d87a7ebca

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLe
import Definitions.hex_97.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegral
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
import Definitions.hex_bf.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecomposition
import Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
import Definitions.hex_d3.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerGL2BoundComplex
import Theorems.hex_8a.hex_37.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_continuous_rad
import Theorems.hex_9b.hex_8d.Thm_GlobalTheory_CompanionTheory_WhittakerGL2Bound_rad_le_right
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhittakerGL2Bound
namespace GlobalTheory.CompanionTheory.WhittakerGL2Bound
theorem _root_.solution (s : ℝ) (hs : 0 < s) : IntegrableOn (rad s) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 s⁻¹ ∪ Set.Ioi s⁻¹ :=
    (Set.Ioc_union_Ioi_eq_Ioi (inv_pos.2 hs).le).symm
  rw [hsplit]
  refine IntegrableOn.union (continuous_rad s).integrableOn_Ioc ?_
  have hb : IntegrableOn (fun r : ℝ => (s ^ 2)⁻¹ * r ^ (-3 : ℝ)) (Set.Ioi s⁻¹) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (inv_pos.2 hs)).const_mul _
  refine Integrable.mono' hb (continuous_rad s).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr0 : 0 < r := (inv_pos.2 hs).trans hr
  rw [Real.norm_of_nonneg (by unfold rad; positivity)]
  exact rad_le_right hs hr0
end GlobalTheory.CompanionTheory.WhittakerGL2Bound
