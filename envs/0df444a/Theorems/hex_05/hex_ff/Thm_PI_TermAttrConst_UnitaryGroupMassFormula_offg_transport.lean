-- Prove2me | Theorems.hex_05.hex_ff.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_offg_transport
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.offg_transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:34.676709+00:00
-- url     : https://prove2.me/theorems/05ff66f2-fb49-57d9-84d8-6188af68accd
-- title:
--   Unitary Group Mass Formula: offg transport
-- statement:
--   The Unitary Group Mass Formula construction uses the offg transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LocPBLatTransport.lean#L183-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LocPBLatTransport.lean#L183-L190

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.offg_transport {F : LFlag S r T} {F₁ F₂ : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
    (hF : IsLift Λ F) (h₁ : IsLift Λ F₁) (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ F₁)
    (hfr : ∀ a, frame F₂ a = n (m (frame F₁ a))) (hzt : F₂.zt = n (m F₁.zt))
    (P : Ideal (𝓞 E)) [P.IsPrime] :
    Formalism.HermitianLatticesTheory.localization₂ P (BLat Λ F F₂) = Formalism.HermitianLatticesTheory.localization₂ P (UU Λ F F₂) ↔
      Formalism.HermitianLatticesTheory.localization₂ P (BLat Λ F F₁) = Formalism.HermitianLatticesTheory.localization₂ P (UU Λ F F₁) := by sorry
