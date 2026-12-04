-- Prove2me | Theorems.hex_30.hex_78.Thm_GlobalTheory_CuspGeneric_WhitEq_colT_eq_stepCoeff
-- name    : GlobalTheory.CuspGeneric.WhitEq.colT_eq_stepCoeff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:37:40.254192+00:00
-- url     : https://prove2.me/theorems/30780c91-61c7-5960-8991-671f05849341
-- title:
--   Whit Eq: col T eq step Coeff
-- statement:
--   The Whit Eq construction uses the col T eq step Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IteratedColumnTransformEqGlobalWhittaker.lean#L112-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IteratedColumnTransformEqGlobalWhittaker.lean#L112-L160

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep
noncomputable section
open MeasureTheory GroundTheory.Automorphic.FourierWhittaker
open GlobalTheory GlobalTheory.CuspGeneric GlobalTheory.CuspGeneric.WhitEq
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.CuspGeneric.WhitEq.colT_eq_stepCoeff {k : ℕ} (hk : k < a) (f : GA E a → ℂ)
    (hf : ∀ (ξ : Fin k → E) g, f (ratGL E a (colGL k ξ) * g) = f g) (g : GA E a) :
    colT (Circle.coeHom.compAddChar (GroundTheory.Global.adelicChar E)) k f g = stepCoeff k f g := by sorry
