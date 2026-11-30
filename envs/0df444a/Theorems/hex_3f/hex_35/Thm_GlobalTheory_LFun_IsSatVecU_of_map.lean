-- Prove2me | Theorems.hex_3f.hex_35.Thm_GlobalTheory_LFun_IsSatVecU_of_map
-- name    : GlobalTheory.LFun.IsSatVecU.of_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:00:10.071816+00:00
-- url     : https://prove2.me/theorems/3f35b212-e437-4187-ab31-9790d8be7479
-- title:
--   Is Sat Vec U: of map
-- statement:
--   The Is Sat Vec U construction uses the of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L238-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/IsSatVecUOfIsSphericalU.lean#L238-L243

import Mathlib
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_82.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinsumDosetIndSmul
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain Formalism.UG GlobalTheory.PRep
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {ϖ ϖ' : L} {q : ℕ} {ρ : Representation ℂ (GU σ n) V} {x : V} {α : Fin (n / 2) → ℂˣ}

theorem GlobalTheory.LFun.IsSatVecU.of_map (hU : IsUnramInv ϖ σ q) {ρ' : Representation ℂ (GU σ n) W}
    (f : V →ₗ[ℂ] W) (hf : ∀ g y, f (ρ g y) = ρ' g (f y)) (hi : Function.Injective f)
    (h : IsSatVecU ϖ q ρ' (f x) α) : IsSatVecU ϖ q ρ x α := by sorry
