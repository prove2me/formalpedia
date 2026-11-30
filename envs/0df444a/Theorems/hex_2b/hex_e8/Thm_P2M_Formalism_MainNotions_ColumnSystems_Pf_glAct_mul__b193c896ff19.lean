-- Prove2me | Theorems.hex_2b.hex_e8.Thm_P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_mul__b193c896ff19
-- name    : P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_mul__b193c896ff19
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:44:38.393051+00:00
-- url     : https://prove2.me/theorems/2be8996c-96f3-5bb0-bfce-65895e5ea90d
-- title:
--   P2 M Formalism Main Notions Column Systems Pf gl Act mul  b193c896ff19: P2 M Formalism Main Notions Column Systems Pf gl Act mul  b193c896ff19
-- statement:
--   The P2 M Formalism Main Notions Column Systems Pf gl Act mul  b193c896ff19 construction uses the P2 M Formalism Main Notions Column Systems Pf gl Act mul  b193c896ff19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/RecursionWithDensities.lean#L13-L29

import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_b3.hex_aa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RecursionWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.PolBridge
variable {K : Type} [Field K] [CharZero K] {N r : ℕ} [NeZero r]

theorem P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_mul__b193c896ff19 (Lt : Letters (Fin N)) (S : Set (Fin N)) (c d : Fin r) (f h : MvPolynomial (Fin N × Fin r) K) :
    glAct K Lt S c d (f * h) = glAct K Lt S c d f * h + f * glAct K Lt S c d h := by sorry

alias «Formalism».«MainNotions».«ColumnSystems».«Pf».«glAct_mul'» := P2M_Formalism_MainNotions_ColumnSystems_Pf_glAct_mul__b193c896ff19
