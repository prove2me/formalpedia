-- Prove2me | Theorems.hex_44.hex_9d.Thm_Formalism_L2_SG_WuDecayPf_mulVec_fix
-- name    : Formalism.L2.SG.WuDecayPf.mulVec_fix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:42:29.155042+00:00
-- url     : https://prove2.me/theorems/449d8165-8915-5294-9089-dd0bd4f79596
-- title:
--   Wu Decay Pf: mul Vec fix
-- statement:
--   The Wu Decay Pf construction uses the mul Vec fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L142-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L142-L144

import Mathlib
import Definitions.hex_a1.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_WuDecay
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WuDecayPf
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.WuDecayPf.mulVec_fix {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) (hx : B *ᵥ x = x) :
    (A * B - 1) *ᵥ x = (A - 1) *ᵥ x := by sorry
