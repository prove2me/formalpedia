-- Prove2me | Theorems.hex_12.hex_8e.Thm_GroundTheory_Global_QuasiCharacter_ofUnitary_one_mul
-- name    : GroundTheory.Global.QuasiCharacter.ofUnitary_one_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T03:47:06.336473+00:00
-- url     : https://prove2.me/theorems/128eaa1d-7872-56b0-9d50-e5ab3c71602e
-- title:
--   Quasi Character: of Unitary one mul
-- statement:
--   The Quasi Character construction uses the of Unitary one mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/WeilGroups/QuasiCharacterDecomposition.lean#L29-L31

import Mathlib
import Definitions.hex_fb.hex_06.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacter
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GroundTheory GroundTheory.Global
noncomputable section
open GroundTheory.Global.QuasiCharacter
variable {K : Type*} [Field K] [NumberField K]

theorem GroundTheory.Global.QuasiCharacter.ofUnitary_one_mul (ψ : QuasiCharacter K) : ofUnitary 1 * ψ = ψ := by sorry
