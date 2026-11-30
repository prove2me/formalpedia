-- Prove2me | Theorems.hex_2a.hex_17.Thm_Formalism_REAL_f1alg_inK_iff
-- name    : Formalism.REAL.f1alg_inK_iff
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:09:41.289669+00:00
-- url     : https://prove2.me/theorems/2a173c3c-9615-4545-856a-058c9f537991
-- title:
--   REAL: f1alg in K iff
-- statement:
--   The REAL construction uses the f1alg in K iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/MemUnitaryGroupIffMulConjTranspose.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/MemUnitaryGroupIffMulConjTranspose.lean#L76-L84

import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.REAL

theorem Formalism.REAL.f1alg_inK_iff {n : ℕ} (ε : Fin n → Bool) (X : Matrix (Fin n) (Fin n) ℂ) :
    inK ε X ↔ Xᴴ = -X ∧ X * Jm ε = Jm ε * X := by sorry
