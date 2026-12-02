-- Prove2me | Theorems.hex_12.hex_9c.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_windows_of_symmetric_dims
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.windows_of_symmetric_dims
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:50:35.69116+00:00
-- url     : https://prove2.me/theorems/129c8ad9-ed26-5725-afc8-037d4d6c319a
-- title:
--   Symmetric Form Blocks: windows of symmetric dims
-- statement:
--   The Symmetric Form Blocks construction uses the windows of symmetric dims property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowOnAdmissible.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/SymmetryWindowOnAdmissible.lean#L17-L20

import Definitions.hex_56.hex_74.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowLevelDimOnAdmissible
import Definitions.hex_c5.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_LvlDimCondition
import Definitions.hex_4c.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryWindowOnAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction

theorem Formalism.MainNotions.G.SymmetricFormBlocks.windows_of_symmetric_dims (D : Formalism.BasicNotions.D7) (h : SymmetryWindowOnAdmissible D) : SymmetryWindowLevelDimOnAdmissible D := by sorry
