-- Prove2me | Theorems.hex_40.hex_9c.Thm_GlobalTheory_CompactHarm_pad_values
-- name    : GlobalTheory.CompactHarm.pad_values
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:49:32.036232+00:00
-- url     : https://prove2.me/theorems/409cd145-2f58-5592-b3c6-a67d3e5a1a62
-- title:
--   Compact Harm: pad values
-- statement:
--   The Compact Harm construction uses the pad values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L168-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockFirstActionMatrixUnitEq.lean#L168-L193

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_f9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueJointTop
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial GlobalTheory.Capelli GlobalTheory.Harm
open GlobalTheory GlobalTheory.CompactHarm
variable {m k l : ℕ}

theorem GlobalTheory.CompactHarm.pad_values (la lb : List ℤ) (a : Fin k → ℕ) (b : Fin l → ℕ)
    (h : la.length + lb.length ≤ m) (hp : la.length ≤ k) (hq : lb.length ≤ l)
    (ha : ∀ c, (a c : ℤ) = la.getD c 0)
    (hb : ∀ d, (b d : ℤ) = if (d : ℕ) < lb.length then -lb.getD (lb.length - 1 - d) 0 else 0) :
    (∀ i : Fin m, (pad la (m - la.length - lb.length) lb).getD i 0 = mixedWeight m a b i) ∧
    (∀ c : Fin k, (pad la (k - la.length) []).getD c 0 = a c) ∧
    ∀ d : Fin l, (pad [] (l - lb.length) lb).getD d.rev 0 = -(b d : ℚ) := by sorry
