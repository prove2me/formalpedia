-- Prove2me | Theorems.hex_0a.hex_e1.Thm_DiscreteGroups_sglob_LConv_mul_apply_last_of_isMirabolic
-- name    : DiscreteGroups.sglob.LConv.mul_apply_last_of_isMirabolic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:26:46.245832+00:00
-- url     : https://prove2.me/theorems/0ae13145-b913-52b4-82dc-82adfd0cc7f4
-- title:
--   LConv: mul apply last of is Mirabolic
-- statement:
--   The LConv construction uses the mul apply last of is Mirabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigB.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvBigB.lean#L19-L26

import Definitions.hex_e1.hex_ac.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigA
import Definitions.hex_a6.hex_7c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBigB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] {m : ℕ}

theorem DiscreteGroups.sglob.LConv.mul_apply_last_of_isMirabolic {a b : GL (Fin (m + 1)) k} (ha : IsP a) (j : Fin (m + 1)) :
    ((a * b : GL (Fin (m + 1)) k) : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j =
      (b : Matrix (Fin (m + 1)) (Fin (m + 1)) k) (Fin.last m) j := by sorry
