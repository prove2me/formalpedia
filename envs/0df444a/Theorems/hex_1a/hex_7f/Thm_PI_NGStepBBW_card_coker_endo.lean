-- Prove2me | Theorems.hex_1a.hex_7f.Thm_PI_NGStepBBW_card_coker_endo
-- name    : PI.NGStepBBW.card_coker_endo
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:31:23.153063+00:00
-- url     : https://prove2.me/theorems/1a7fa5ff-b1d0-51fe-bae0-a8eaf14ebd0a
-- title:
--   NGStep BBW: card coker endo
-- statement:
--   The NGStep BBW construction uses the card coker endo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L94-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/MatIdxB.lean#L94-L109

import Mathlib
import Definitions.hex_23.hex_35.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SmithMat
import Definitions.hex_ae.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_MatIdxB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NGStepBBW

theorem PI.NGStepBBW.card_coker_endo {R N : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup N] [Module R N] [Module.Free R N] [Module.Finite R N]
    (ψ : N →ₗ[R] N) (hψ : LinearMap.det ψ ≠ 0) :
    Nat.card (N ⧸ LinearMap.range ψ) = Nat.card (R ⧸ Ideal.span {LinearMap.det ψ}) := by sorry
