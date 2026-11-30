-- Prove2me | Theorems.hex_39.hex_58.Thm_Formalism_MainNotions_DIV_HookProducts_HookLengthProduct_D_shift
-- name    : Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.D_shift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T18:47:33.358807+00:00
-- url     : https://prove2.me/theorems/3958e894-d416-541e-80c4-d22a7fc6176f
-- title:
--   Hook Length Product: D shift
-- statement:
--   The Hook Length Product construction uses the D shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L95-L103

import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts
open Formalism.MainNotions.DIV.HookProducts.HookLengthProduct
open Finset

theorem Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.D_shift (n : ℕ) (a : ℕ → ℕ) (h1 : ∀ i < n, 1 ≤ a i) :
    D n a = D n (fun i => a i - 1) := by sorry
