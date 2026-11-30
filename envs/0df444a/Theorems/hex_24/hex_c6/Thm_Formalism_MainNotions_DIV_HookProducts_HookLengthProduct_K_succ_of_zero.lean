-- Prove2me | Theorems.hex_24.hex_c6.Thm_Formalism_MainNotions_DIV_HookProducts_HookLengthProduct_K_succ_of_zero
-- name    : Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.K_succ_of_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:12:33.200114+00:00
-- url     : https://prove2.me/theorems/24c6bdde-7134-42fb-ad44-4ed62c0b47f6
-- title:
--   Hook Length Product: K succ of zero
-- statement:
--   The Hook Length Product construction uses the K succ of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/HookProd.lean#L19-L20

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

theorem Formalism.MainNotions.DIV.HookProducts.HookLengthProduct.K_succ_of_zero (m : ℕ) (a : ℕ → ℕ) (h : a m = 0) (c : ℕ) : K (m + 1) a c = K m a c := by sorry
