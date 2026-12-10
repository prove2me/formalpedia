-- Prove2me | Theorems.hex_02.hex_1e.Thm_GlobalTheory_ConeMono_ev_apply
-- name    : GlobalTheory.ConeMono.ev_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:53:11.949801+00:00
-- url     : https://prove2.me/theorems/021e9a66-f842-5f25-9510-7524bf71c6c1
-- title:
--   Cone Mono: ev apply
-- statement:
--   The Cone Mono construction uses the ev apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermIdeal.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TermIdeal.lean#L14-L14

import Mathlib
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Definitions.hex_f9.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermIdeal
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b8.hex_97.Thm_GlobalTheory_FamAlg_ev_apply
import Theorems.hex_f5.hex_8d.Thm_GlobalTheory_TorsionMatrix_ev_apply
import Theorems.hex_b8.hex_5f.Thm_GlobalTheory_ZM_FormsFamily_ev_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan
open GlobalTheory GlobalTheory.ConeMono
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.ConeMono.ev_apply (a b : X) (β : LinearMap.BilinForm ℤ X) : ev a b β = β a b := by sorry

attribute [defeq] GlobalTheory.ConeMono.ev_apply
