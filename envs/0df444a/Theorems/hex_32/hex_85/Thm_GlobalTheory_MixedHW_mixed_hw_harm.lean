-- Prove2me | Theorems.hex_32.hex_85.Thm_GlobalTheory_MixedHW_mixed_hw_harm
-- name    : GlobalTheory.MixedHW.mixed_hw_harm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:17:24.95464+00:00
-- url     : https://prove2.me/theorems/3285907b-fc20-513a-ae2c-8be1d9ce694b
-- title:
--   Mixed HW: mixed hw harm
-- statement:
--   The Mixed HW construction uses the mixed hw harm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L61-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CapelliHighestWeightVanishing.lean#L61-L124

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

theorem GlobalTheory.MixedHW.mixed_hw_harm : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), x - Formalism.BasicNotions.TH.cPair R S = k →
    x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ f : Formalism.BasicNotions.TH.Pol P Q R S, f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x →
    (∀ l ∈ f.vars, Formalism.BasicNotions.TH.linePos l = true) →
    (∀ i j : Fin (P + Q), i < j → GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S) i j f = 0) ∧
    (∀ i : Fin (P + Q), GlobalTheory.Capelli.mixedOp ℂ (GlobalTheory.LowIrr.zR P Q R S) (GlobalTheory.LowIrr.yS P Q R S) i i f =
      GlobalTheory.LowIrr.kap P Q k k' i • f) ∧
    ∀ (c : Fin R) (d : Fin S), ∑ i, MvPolynomial.pderiv (GlobalTheory.LowIrr.zR P Q R S (c, i))
      (MvPolynomial.pderiv (GlobalTheory.LowIrr.yS P Q R S (d, i)) f) = 0 := by sorry
