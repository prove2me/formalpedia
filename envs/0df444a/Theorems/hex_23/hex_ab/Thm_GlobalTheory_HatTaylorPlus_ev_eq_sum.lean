-- Prove2me | Theorems.hex_23.hex_ab.Thm_GlobalTheory_HatTaylorPlus_ev_eq_sum
-- name    : GlobalTheory.HatTaylorPlus.ev_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:00:54.228561+00:00
-- url     : https://prove2.me/theorems/23ab8d81-ae09-5551-bdba-7d14dd1a5c47
-- title:
--   Hat Taylor Plus: ev eq sum
-- statement:
--   The Hat Taylor Plus construction uses the ev eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsTaylorCoeffLeibnizRule.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/PlusHatsTaylorCoeffLeibnizRule.lean#L35-L37

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_d7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PlusHatsTaylorCoeffLeibnizRule
import Theorems.hex_dd.hex_bc.Thm_Formalism_FourierDecayAlt_P_Mx7_ev_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatTaylorPlus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF Polynomial
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
omit [Algebra ℂ A]

theorem GlobalTheory.HatTaylorPlus.ev_eq_sum (f : ℕ → A) (P : A[X]) (n : ℕ) (h : P.natDegree < n) :
    ev f P = ∑ j ∈ Finset.range n, f j * P.coeff j := by sorry
