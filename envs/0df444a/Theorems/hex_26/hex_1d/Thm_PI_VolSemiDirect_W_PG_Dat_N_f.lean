-- Prove2me | Theorems.hex_26.hex_1d.Thm_PI_VolSemiDirect_W_PG_Dat_N_f
-- name    : PI.VolSemiDirect.W.PG.Dat.N_f
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:48:35.315872+00:00
-- url     : https://prove2.me/theorems/261d3795-c6b1-46e6-987d-805a310158ce
-- title:
--   Dat: N f
-- statement:
--   The Dat construction uses the N f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModVec.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModVec.lean#L66-L79

import Mathlib
import Definitions.hex_ea.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_HermitianIsotropicProjComplement
import Definitions.hex_2f.hex_e7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModVec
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
variable (D : Dat A n r)
variable {D}

theorem PI.VolSemiDirect.W.PG.Dat.N_f (H : D.Hyp) {S : (n → A) →ₗ[A] (n → A)} (hS : D.FixEZ S) (hU : D.Uni S) (b : Fin r) :
    S (D.f b) = D.f b + D.pW (S (D.f b)) + ∑ a, D.h (D.f a) (S (D.f b)) • D.e a := by sorry
