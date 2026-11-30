-- Prove2me | Theorems.hex_2c.hex_34.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_DT_cancel_rows
-- name    : Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.cancel_rows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:48.914424+00:00
-- url     : https://prove2.me/theorems/2c344424-217a-5ff5-9629-30c4357ead37
-- title:
--   DT: cancel rows
-- statement:
--   The DT construction uses the cancel rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L1328-L1338
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/EvaluationAtUniformizerPower.lean#L1328-L1338

import Mathlib
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_7c.hex_54.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillerLevCoreOf
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_70.hex_82.Def_Formalism_SharpRestriction_LevelLetterCocycles_CardBasisEq
import Definitions.hex_10.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniformizerMemDeltaInvariants
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
import Definitions.hex_3a.hex_72.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmaDN0OfAdmits
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT
variable {L : Type} [Field L]

theorem Formalism.MainNotions.RamifiedCoefficientChains.Sh.DT.cancel_rows {r : ℕ} (Em E0 Xm X0 Bl : Matrix (Fin r) (Fin r) (PowerSeries L)) (nE : Fin r → ℕ)
    (hE : ∀ a c, Em a c = X ^ nE a * E0 a c) (hX : ∀ a c, Xm a c = X ^ nE a * X0 a c)
    (hmul : Xm = Em * Bl) (hX0 : constantCoeff X0.det ≠ 0) : constantCoeff E0.det ≠ 0 := by sorry
