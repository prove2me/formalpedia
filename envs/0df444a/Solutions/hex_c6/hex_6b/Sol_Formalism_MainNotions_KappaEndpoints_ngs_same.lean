-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.ngs_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:08:18.407341+00:00
-- url     : https://prove2.me/submissions/d25d44fa-7d62-42ef-8623-d2de92eafe7b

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
import Theorems.hex_62.hex_0a.Thm_Formalism_MainNotions_KappaEndpoints_ngs_add_right
import Theorems.hex_0d.hex_bf.Thm_Formalism_MainNotions_KappaEndpoints_ngs_low_X
import Theorems.hex_90.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_h_X_X
import Theorems.hex_87.hex_3d.Thm_Formalism_MainNotions_BridgeLemma_h_X_f
import Theorems.hex_65.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_h_f_X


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ}
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution (Fr : FrameD H r) (C : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (hC : NgLow C) (a b : Fin (r + 1)) :
    H.h (∑ c, C a c • Fr.f c) (∑ c, C b c • Fr.f c) = H.h (Fr.f a) (Fr.f b) := by
  have ha := ngs_low_X Fr C hC a
  have hb := ngs_low_X Fr C hC b
  have ea : ∑ c, C a c • Fr.f c = Fr.f a + (∑ c, C a c • Fr.f c - Fr.f a) := by abel
  have eb : ∑ c, C b c • Fr.f c = Fr.f b + (∑ c, C b c • Fr.f c - Fr.f b) := by abel
  rw [ea, eb, H.h_add_left, ngs_add_right, ngs_add_right, h_f_X Fr hb, h_X_f Fr ha, h_X_X Fr ha hb]
  ring
end Formalism.MainNotions.KappaEndpoints
