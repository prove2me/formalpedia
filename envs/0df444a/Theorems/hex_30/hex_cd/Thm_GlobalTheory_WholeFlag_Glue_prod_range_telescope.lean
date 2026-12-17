-- Prove2me | Theorems.hex_30.hex_cd.Thm_GlobalTheory_WholeFlag_Glue_prod_range_telescope
-- name    : GlobalTheory.WholeFlag.Glue.prod_range_telescope
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:20:18.593979+00:00
-- url     : https://prove2.me/theorems/30cd3e16-4a38-56d2-8cf3-ad7ab56e2e4e
-- title:
--   Glue: prod range telescope
-- statement:
--   The Glue construction uses the prod range telescope property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L88-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CramerTriBlockTriangular.lean#L88-L97

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_84.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CramerTriBlockTriangular
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.prod_range_telescope {K : Type} [Field K] (f : ℕ → K) (g : ℕ) (hf : ∀ k, k ≤ g → f k ≠ 0) :
    ∀ n, n ≤ g → ∏ k ∈ Finset.range n, f k / f (k + 1) = f 0 / f n := by sorry
