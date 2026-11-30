-- Prove2me | Theorems.hex_16.hex_fe.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_ExFam_of_tensor
-- name    : Formalism.MainNotions.LowestKTypeMultiplicity.ExFam_of_tensor
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:38.842128+00:00
-- url     : https://prove2.me/theorems/16fe0091-b00a-5c15-8179-6d16b5b81628
-- title:
--   Lowest KType Multiplicity: Ex Fam of tensor
-- statement:
--   The Lowest KType Multiplicity construction uses the Ex Fam of tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1652-L1719
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LowestKTypeMultiplicity.lean#L1652-L1719

import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LowestKTypeMultiplicity
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.BesselShellMomentBounds
attribute [instance] DSPk.i1 DSPk.i2 DSPk.i3

theorem Formalism.MainNotions.LowestKTypeMultiplicity.ExFam_of_tensor (D : D7) (Ch Cg Cq : ℝ) (hCg : 1 ≤ Cg) (h18 : Formalism.MainNotions.OnePlaceEstimates.adm18 D) (h18d : Formalism.MainNotions.OnePlaceEstimates.DualTranslationPrinciple D)
    (hU : UnitDich D Ch Cg Cq) : ExFam D Ch Cg Cq := by sorry
