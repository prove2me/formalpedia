-- Prove2me | Theorems.hex_10.hex_4f.Thm_GlobalTheory_UnramCompositum_exists_galois_above
-- name    : GlobalTheory.UnramCompositum.exists_galois_above
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T08:57:45.660028+00:00
-- url     : https://prove2.me/theorems/104f7fc6-7756-4ffd-93c0-e34f5783350e
-- title:
--   Unram Compositum: exists galois above
-- statement:
--   The Unram Compositum construction uses the exists galois above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositumIntermediateFieldExistsPlaceValuationE.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompositumIntermediateFieldExistsPlaceValuationE.lean#L46-L52

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_1a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompositumIntermediateFieldExistsPlaceValuationE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramCompositum

theorem GlobalTheory.UnramCompositum.exists_galois_above (K : Type) [Field K] [NumberField K] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N) (_ : Algebra K N), IsGalois ℚ N := by sorry
