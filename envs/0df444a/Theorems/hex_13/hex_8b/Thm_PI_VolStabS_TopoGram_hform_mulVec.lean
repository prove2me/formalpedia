-- Prove2me | Theorems.hex_13.hex_8b.Thm_PI_VolStabS_TopoGram_hform_mulVec
-- name    : PI.VolStabS.TopoGram.hform_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:41:38.509425+00:00
-- url     : https://prove2.me/theorems/138bbb5c-5673-44bc-ae2d-f3751335f064
-- title:
--   Topo Gram: hform mul Vec
-- statement:
--   The Topo Gram construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoGram.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/TopoGram.lean#L16-L22

import Mathlib
import Definitions.hex_4a.hex_d0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_NuInvLoc
import Definitions.hex_c8.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TopoGram
import Theorems.hex_43.hex_28.Thm_Formalism_UG_P_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS PI.VolStabS.TopoGram
open Matrix
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem PI.VolStabS.TopoGram.hform_mulVec (σ : A →+* A) (J G : Matrix n n A) (x y : n → A) :
    Formalism.UG.hform σ J (G *ᵥ x) (G *ᵥ y) = Formalism.UG.hform σ (Formalism.UG.cT σ G * J * G) x y := by sorry
