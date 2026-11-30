-- Prove2me | Theorems.hex_1d.hex_b5.Thm_PI_VolSemiDirect_W_single_rat
-- name    : PI.VolSemiDirect.W.single_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:27:03.636843+00:00
-- url     : https://prove2.me/theorems/1db50f75-1e2a-4640-ac5f-e38312cc09ba
-- title:
--   W: single rat
-- statement:
--   The W construction uses the single rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjRat.lean#L105-L110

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

theorem PI.VolSemiDirect.W.single_rat (j : Fin M) :
    (Pi.single j 1 : Fin M → R ⊗[F] E) = ratV (F := F) R (Pi.single j 1) := by sorry
