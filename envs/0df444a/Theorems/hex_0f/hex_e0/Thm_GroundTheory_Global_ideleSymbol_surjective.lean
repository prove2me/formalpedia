-- Prove2me | Theorems.hex_0f.hex_e0.Thm_GroundTheory_Global_ideleSymbol_surjective
-- name    : GroundTheory.Global.ideleSymbol_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:23:08.39726+00:00
-- url     : https://prove2.me/theorems/0fe0e029-b7d3-595f-9d98-4c9cbaabee01
-- title:
--   Global: idele Symbol surjective
-- statement:
--   The Global construction uses the idele Symbol surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Surjective.lean#L68-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/Surjective.lean#L68-L103

import Mathlib
import Definitions.hex_b4.hex_af.Def_GroundTheory_GlobalFields_NormResidueSymbol_RestrictNormalInfiniteLocalSymbol
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_99.hex_2c.Def_GroundTheory_GlobalFields_NormResidueSymbol_Surjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IdeleGroup IntermediateField
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
attribute [local instance] galCommGroup

theorem GroundTheory.Global.ideleSymbol_surjective : Function.Surjective (ideleSymbol K L) := by sorry
