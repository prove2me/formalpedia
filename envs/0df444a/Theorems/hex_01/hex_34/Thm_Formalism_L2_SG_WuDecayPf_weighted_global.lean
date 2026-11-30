-- Prove2me | Theorems.hex_01.hex_34.Thm_Formalism_L2_SG_WuDecayPf_weighted_global
-- name    : Formalism.L2.SG.WuDecayPf.weighted_global
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:42:22.58744+00:00
-- url     : https://prove2.me/theorems/013479d6-7ba8-5f9e-bf9e-b23e284c095e
-- title:
--   Wu Decay Pf: weighted global
-- statement:
--   The Wu Decay Pf construction uses the weighted global property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L101-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/WuDecayPf.lean#L101-L133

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

theorem Formalism.L2.SG.WuDecayPf.weighted_global (hC : CoefWeighted X) (x0 : X.B.I.Ginf) :
    ∫⁻ y, ‖mX X (x0⁻¹ * y)‖ₑ * ENNReal.ofReal (normInf X y ^ N1 X) ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ := by sorry
