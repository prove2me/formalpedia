-- Prove2me | Theorems.hex_11.hex_e4.Thm_Formalism_MainNotions_BridgeLemma_level_exponent_of_lower_bound
-- name    : Formalism.MainNotions.BridgeLemma.level_exponent_of_lower_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:02:39.256867+00:00
-- url     : https://prove2.me/theorems/11e47f2e-85fa-4c86-a5aa-1e3fa6ae7d6a
-- title:
--   Bridge Lemma: level exponent of lower bound
-- statement:
--   The Bridge Lemma construction uses the level exponent of lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyExponentOfFormalDegree.lean#L283-L385
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilyExponentOfFormalDegree.lean#L283-L385

import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b5.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaBoundOnBoundary
import Definitions.hex_24.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VandermondeRatioHarmonic
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset

theorem Formalism.MainNotions.BridgeLemma.level_exponent_of_lower_bound {D : D7} {large₂ : SizeData₂ D} {C0 C' Cl Cg cb Cu cT CT C3' C4 : ℝ} (h40 : 40 ≤ Cl)
    (hC : C3' + 3 ≤ C4) : LocalBesselAndTopKernel.LowerVolumeImpliesUpper D large₂ C0 C' Cl Cg cb Cu cT CT C3' C4 := by sorry
