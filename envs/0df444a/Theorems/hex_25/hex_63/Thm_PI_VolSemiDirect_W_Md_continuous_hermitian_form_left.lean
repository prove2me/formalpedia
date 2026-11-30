-- Prove2me | Theorems.hex_25.hex_63.Thm_PI_VolSemiDirect_W_Md_continuous_hermitian_form_left
-- name    : PI.VolSemiDirect.W.Md.continuous_hermitian_form_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:05:34.102518+00:00
-- url     : https://prove2.me/theorems/2563587d-5d57-400a-a586-dae40b3cc729
-- title:
--   Md: continuous hermitian form left
-- statement:
--   The Md construction uses the continuous hermitian form left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModOne.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModOne.lean#L17-L21

import Mathlib
import Definitions.hex_c1.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModDefs
import Definitions.hex_88.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_StabilizerFixesFrameVector
import Definitions.hex_ee.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ModOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolSemiDirect PI.VolSemiDirect.W PI.VolSemiDirect.W.Md
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)

theorem PI.VolSemiDirect.W.Md.continuous_hermitian_form_left [IsTopologicalRing (R ⊗[F] E)] (u : Fin M → R ⊗[F] E) :
    Continuous fun w : Fin M → R ⊗[F] E => hR R σ J u w := by sorry
