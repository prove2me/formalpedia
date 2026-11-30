-- Prove2me | Theorems.hex_29.hex_48.Thm_P2M_PI_VolSemiDirect_W_lin_eq_toLin__ec361944f34d
-- name    : P2M_PI_VolSemiDirect_W_lin_eq_toLin__ec361944f34d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:27:02.048196+00:00
-- url     : https://prove2.me/theorems/29483983-ebd4-41d2-bc1b-47656b63863e
-- title:
--   P2 M PI Vol Semi Direct W lin eq to Lin  ec361944f34d: P2 M PI Vol Semi Direct W lin eq to Lin  ec361944f34d
-- statement:
--   The P2 M PI Vol Semi Direct W lin eq to Lin  ec361944f34d construction uses the P2 M PI Vol Semi Direct W lin eq to Lin  ec361944f34d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjStep.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SemidirectVolume/ProjStep.lean#L18-L22

import Mathlib
import Definitions.hex_10.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjHA
import Definitions.hex_de.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_SemiDefs
import Definitions.hex_f0.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemidirectVolume_ProjStep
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
open scoped TensorProduct

theorem P2M_PI_VolSemiDirect_W_lin_eq_toLin__ec361944f34d {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R]
    [Algebra F R] {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (g : HA R σ J) :
    LinearMap.toMatrix' (lin R σ J g) =
      ((HA.mat R σ J g : GL (Fin M) (R ⊗[F] E)) : Matrix (Fin M) (Fin M) (R ⊗[F] E)) := by sorry

alias «PI».«VolSemiDirect».«W».«lin_eq_toLin'» := P2M_PI_VolSemiDirect_W_lin_eq_toLin__ec361944f34d
