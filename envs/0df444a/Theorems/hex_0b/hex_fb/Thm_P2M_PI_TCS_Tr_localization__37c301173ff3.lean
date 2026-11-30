-- Prove2me | Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3
-- name    : P2M_PI_TCS_Tr_localization__37c301173ff3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:30:40.124054+00:00
-- url     : https://prove2.me/theorems/0bfbf446-d131-4f4b-a6fc-129954534ca1
-- title:
--   P2 M PI TCS Tr localization  37c301173ff3: P2 M PI TCS Tr localization  37c301173ff3
-- statement:
--   The P2 M PI TCS Tr localization  37c301173ff3 construction uses the P2 M PI TCS Tr localization  37c301173ff3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/MemSpanImageEquiv.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/MemSpanImageEquiv.lean#L42-L47

import Mathlib
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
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
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {γ : S.V ≃ₗ[E] S.V}

theorem P2M_PI_TCS_Tr_localization__37c301173ff3 {p : Ideal (𝓞 E)} [p.IsPrime] {A₂ A : Submodule (𝓞 E) S.V} (h : Tr γ A₂ A) :
    Tr γ (Formalism.HermitianLatticesTheory.localization₂ p A₂) (Formalism.HermitianLatticesTheory.localization₂ p A) := by sorry

alias «PI».«TCS».«Tr».«localization₂» := P2M_PI_TCS_Tr_localization__37c301173ff3
