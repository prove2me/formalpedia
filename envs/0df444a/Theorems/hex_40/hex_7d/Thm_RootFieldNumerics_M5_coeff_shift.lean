-- Prove2me | Theorems.hex_40.hex_7d.Thm_RootFieldNumerics_M5_coeff_shift
-- name    : RootFieldNumerics.M5.coeff_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:11:12.724634+00:00
-- url     : https://prove2.me/theorems/407da0e3-0c87-56e0-b9e6-d8a8f6de1539
-- title:
--   M5: coeff shift
-- statement:
--   The M5 construction uses the coeff shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean#L30-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/CoeffShift.lean#L30-L93

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_e9.hex_09.Def_Development_WeilBound_CoreStatements_FlagImmersions_CoeffShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics RootFieldNumerics.M5

theorem RootFieldNumerics.M5.coeff_shift {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (x0 : ι) (s n : ℕ) (a : ι →₀ ℕ)
    (h : ∑ x, a x = n + s) :
    coeff a (X x0 ^ s * (∑ x, (-w x) • (X x : MvPolynomial ι ℝ)) ^ n) =
      (-1) ^ n * (n.factorial : ℝ) * (s.factorial : ℝ) *
        (∏ x, (Polynomial.C (((a x).factorial : ℝ)⁻¹) *
          (Polynomial.C (w x) + if x = x0 then Polynomial.X else 0) ^ a x)).coeff s := by sorry
