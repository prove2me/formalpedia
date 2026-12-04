-- Prove2me | solution 1 for GlobalTheory.ThetaCompare.clnd_iff_of_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:32:57.214854+00:00
-- url     : https://prove2.me/submissions/60ad8027-2f55-47a1-8074-d37e98fc80a3

import Mathlib
import Definitions.hex_51.hex_2f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGen
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_be.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSectionsClosedFibre
import Definitions.hex_b2.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGeneratorOfBasis
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_38.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsPrincipalIdealRingOfIsLocalization
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianOfUniformisationOverDvr
import Definitions.hex_4c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UnitMulClauseOfGeneratesIffNonzero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaCompare
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection GlobalTheory.IndefiniteRowSideFullHecke.ThetaSectionsClosedFibre
namespace GlobalTheory.ThetaCompare
theorem _root_.solution (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] :
    CLND V ↔ IsAdicComplete (maximalIdeal V) V :=
  ⟨fun ⟨_, _, _, _, h⟩ => h, fun h => ⟨inferInstance, inferInstance, inferInstance, inferInstance, h⟩⟩
end GlobalTheory.ThetaCompare
