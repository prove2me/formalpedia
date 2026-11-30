-- Prove2me | Theorems.hex_20.hex_f7.Thm_FockRaiseLowGrade_minus_eq
-- name    : FockRaiseLowGrade.minus_eq
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:22:08.141792+00:00
-- url     : https://prove2.me/theorems/20f71a9f-7901-495b-9b38-72d48ac590ce
-- title:
--   Fock Raise Low Grade: minus eq
-- statement:
--   The Fock Raise Low Grade construction uses the minus eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockRaisingLowering/RaisingLoweringSplit.lean#L73-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FockRaisingLowering/RaisingLoweringSplit.lean#L73-L108

import Mathlib
import Definitions.hex_f4.hex_a0.Def_Formalism_PeriodIntegrals_JointBlockShapes_MinusPart
import Definitions.hex_8e.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_SameSign
import Definitions.hex_f7.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FockRaisingLowering_RaisingLoweringSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockRaiseLowGrade
open MvPolynomial FockH1Action
variable {σ : Type*}

theorem FockRaiseLowGrade.minus_eq (R L : Module.End ℂ (MvPolynomial σ ℂ))
    (hR : ∀ (d : ℕ) (P : MvPolynomial σ ℂ), P ∈ homog σ d → R P ∈ homog σ (d + 2))
    (hL : ∀ (e : ℕ) (P : MvPolynomial σ ℂ),
      homogeneousComponent e (L P) = L (homogeneousComponent (e + 2) P))
    (P : MvPolynomial σ ℂ) : minusPart (R + L) P = L P := by sorry
