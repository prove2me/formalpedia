-- Prove2me | Theorems.hex_15.hex_c9.Thm_GlobalTheory_MomOne_proj_comm
-- name    : GlobalTheory.MomOne.proj_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:05:48.088701+00:00
-- url     : https://prove2.me/theorems/15c92d47-2c01-5348-b106-2978af9454cf
-- title:
--   Mom One: proj comm
-- statement:
--   The Mom One construction uses the proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LintegralLeOfHighest.lean#L51-L67

import Mathlib
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CayleyExistsAndAny
import Definitions.hex_19.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralLeOfHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.MomOne
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {τ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem GlobalTheory.MomOne.proj_comm (hτ : IsURepOn (UJset ε) τ) (M : Submodule ℂ H) [FiniteDimensional ℂ M]
    (hM : IsKStableOn ε τ M) {g : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Kset ε) (x : H) :
    M.starProjection (τ g x) = τ g (M.starProjection x) := by sorry
