-- Prove2me | Theorems.hex_3a.hex_1b.Thm_PI_VolSemiDirect_W_PG_Dat_N_skew
-- name    : PI.VolSemiDirect.W.PG.Dat.N_skew
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T13:48:30.403187+00:00
-- url     : https://prove2.me/theorems/3a1b1ee2-175d-4e98-a794-b08a461ada50
-- title:
--   Dat: N skew
-- statement:
--   The Dat construction uses the N skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ReflectionFixesNormal.lean#L129-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ReflectionFixesNormal.lean#L129-L142

import Mathlib
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
import Definitions.hex_cc.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ReflectionFixesNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.PG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.VolSemiDirect.W.PG.Dat
variable {D : Dat A n r}

theorem PI.VolSemiDirect.W.PG.Dat.N_skew (H : D.Hyp) {S : (n → A) →ₗ[A] (n → A)} (hS : D.FixEZ S) (hU : D.Uni S) (a b : Fin r) :
    D.h (D.f a) (S (D.f b)) + D.σA (D.h (D.f b) (S (D.f a))) +
      D.h (D.pW (S (D.f a))) (D.pW (S (D.f b))) = 0 := by sorry
