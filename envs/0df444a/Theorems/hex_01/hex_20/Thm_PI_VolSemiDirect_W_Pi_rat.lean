-- Prove2me | Theorems.hex_01.hex_20.Thm_PI_VolSemiDirect_W_Pi_rat
-- name    : PI.VolSemiDirect.W.Pi_rat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:27:54.511159+00:00
-- url     : https://prove2.me/theorems/0120de7d-cfff-44b1-9bdc-0b56c6ce4d33
-- title:
--   W: Pi rat
-- statement:
--   The W construction uses the Pi rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L98-L103

import Mathlib
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
import Definitions.hex_ab.hex_fc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {M : ℕ}
  (J : Matrix (Fin M) (Fin M) E) {r : ℕ} (P : Frame E M r) (T : F)
variable {σ J P T}
variable (R : Type) [CommRing R] [Algebra F R]

theorem PI.VolSemiDirect.W.Pi_rat (g : HA R σ J) (γ : GL (Fin M) E)
    (hγ : Formalism.UG.bc (inclR (F := F) R) γ = (g : HR R σ J).1) (v : Fin M → E) :
    (datR R σ J P T).Pi (lin R σ J g) (ratV (F := F) R v) =
      ratV (F := F) R ((datE σ J P T).Pi (Matrix.mulVecLin (γ : Matrix (Fin M) (Fin M) E)) v) := by sorry
