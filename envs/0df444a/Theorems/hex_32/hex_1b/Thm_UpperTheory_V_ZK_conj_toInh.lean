-- Prove2me | Theorems.hex_32.hex_1b.Thm_UpperTheory_V_ZK_conj_toInh
-- name    : UpperTheory.V.ZK.conj_toInh
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:30:42.250138+00:00
-- url     : https://prove2.me/theorems/321b6abc-dc53-5812-ab17-14cdf60c6c76
-- title:
--   ZK: conj to Inh
-- statement:
--   The ZK construction uses the conj to Inh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L202-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L202-L206

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}
variable [Group G]

theorem UpperTheory.V.ZK.conj_toInh (k : G) (n : ℕ) (y : Ch A G (n + 1)) :
    cm A (MulAut.conj k⁻¹).toMonoidHom n (toInh A G n y) = toInh A G n (hmap A (· * k) (n + 1) y) := by sorry
