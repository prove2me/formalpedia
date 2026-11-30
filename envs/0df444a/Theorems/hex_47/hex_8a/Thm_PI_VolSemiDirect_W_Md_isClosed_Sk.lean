-- Prove2me | Theorems.hex_47.hex_8a.Thm_PI_VolSemiDirect_W_Md_isClosed_Sk
-- name    : PI.VolSemiDirect.W.Md.isClosed_Sk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:03:35.568031+00:00
-- url     : https://prove2.me/theorems/478aee9e-f17a-4bc2-a73c-205fac177092
-- title:
--   Md: is Closed Sk
-- statement:
--   The Md construction uses the is Closed Sk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModOne.lean#L42-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ModOne.lean#L42-L53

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

theorem PI.VolSemiDirect.W.Md.isClosed_Sk [IsTopologicalRing R] [IsTopologicalRing (R ⊗[F] E)] [T2Space (R ⊗[F] E)]
    (r : ℕ) : IsClosed (Sk R σ r : Set (Fin r → Fin r → R ⊗[F] E)) := by sorry
