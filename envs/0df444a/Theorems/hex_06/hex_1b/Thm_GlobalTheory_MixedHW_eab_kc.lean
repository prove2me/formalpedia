-- Prove2me | Theorems.hex_06.hex_1b.Thm_GlobalTheory_MixedHW_eab_kc
-- name    : GlobalTheory.MixedHW.eab_kc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:18:12.357056+00:00
-- url     : https://prove2.me/theorems/061bb65e-a6aa-5b8c-8c44-a91efa9c122b
-- title:
--   Mixed HW: eab kc
-- statement:
--   The Mixed HW construction uses the eab kc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L42-L45

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_d7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliHighestWeightVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CompactHarm
open GlobalTheory GlobalTheory.MixedHW
variable {P Q R S : ℕ}

theorem GlobalTheory.MixedHW.eab_kc (a b : Fin P) : IsKC (Eab (.inl a) (.inl b) : Mat P Q) := by sorry
