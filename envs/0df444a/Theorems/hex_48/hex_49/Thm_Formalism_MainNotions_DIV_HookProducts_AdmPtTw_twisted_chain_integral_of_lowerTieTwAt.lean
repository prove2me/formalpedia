-- Prove2me | Theorems.hex_48.hex_49.Thm_Formalism_MainNotions_DIV_HookProducts_AdmPtTw_twisted_chain_integral_of_lowerTieTwAt
-- name    : Formalism.MainNotions.DIV.HookProducts.AdmPtTw.twisted_chain_integral_of_lowerTieTwAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:49:52.968362+00:00
-- url     : https://prove2.me/theorems/4849e352-7f99-5b40-a4d7-69ab3a7a2b4f
-- title:
--   Adm Pt Tw: twisted chain integral of lower Tie Tw At
-- statement:
--   The Adm Pt Tw construction uses the twisted chain integral of lower Tie Tw At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L114-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPtTw.lean#L114-L115

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_82.hex_14.Def_Formalism_LocalToGlobal_HilbertRowConditions_RowPin
import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPtTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Ker NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPtTw
variable {D : D7} {T : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup}

theorem Formalism.MainNotions.DIV.HookProducts.AdmPtTw.twisted_chain_integral_of_lowerTieTwAt (h : ∀ u μ, μ ≠ D.what₂.mu0 → LowerTieTwAt D T u μ) : Formalism.MainNotions.WeightDegreeSizes.TwistedChainIntegral D T := by sorry
