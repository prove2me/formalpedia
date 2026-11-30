-- Prove2me | Theorems.hex_1f.hex_9b.Thm_Formalism_MainNotions_KappaEndpoints_remainder_of_corank_remainder
-- name    : Formalism.MainNotions.KappaEndpoints.remainder_of_corank_remainder
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:23:30.998574+00:00
-- url     : https://prove2.me/theorems/1f9b0aad-5620-52b5-9e96-09ab1fb7ee97
-- title:
--   Kappa Endpoints: remainder of corank remainder
-- statement:
--   The Kappa Endpoints construction uses the remainder of corank remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L3618-L3625
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/KappaEndpoints.lean#L3618-L3625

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (large₂ : SizeData₂ D) (X : TermTie D)

theorem Formalism.MainNotions.KappaEndpoints.remainder_of_corank_remainder {C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 Ch Cp Cc : ℝ} {Cn : ℕ} (N : ℕ)
    (hH : NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0) (hCh : 0 ≤ Ch) (hN3 : 3 * Cn ≤ N) (hN : 11 ≤ N) (hCN : ComplexParameterFamilyContinuity ≤ N) (hCT : CT ≤ N)
    (hk : k2R0 N * D.R.m ^ 2 ≤ D.R.k) (h : CorankRemainder large₂ X C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 Ch Cp Cc Cn) :
    SingleTermRemainder large₂ X C' Cl Cg cb Cu cT CT C0 CH Cs ComplexParameterFamilyContinuity C4 (Ch + 1) (Cp + 2 * Cn + 10) Cc := by sorry
