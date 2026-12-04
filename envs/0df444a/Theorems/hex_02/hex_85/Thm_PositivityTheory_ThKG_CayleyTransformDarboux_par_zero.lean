-- Prove2me | Theorems.hex_02.hex_85.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_par_zero
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.par_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:37.619525+00:00
-- url     : https://prove2.me/theorems/0285f6d7-be4c-5cf2-8aa9-423404f56cf5
-- title:
--   Cayley Transform Darboux: par zero
-- statement:
--   The Cayley Transform Darboux construction uses the par zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ParZero.lean#L99-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/ParZero.lean#L99-L173

import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
import Definitions.hex_1b.hex_f9.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ParZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {R S R₁ S₁ : ℕ}
variable {ι M M₁ : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup M₁] [Module ℂ M₁]

theorem PositivityTheory.ThKG.CayleyTransformDarboux.par_zero {m : Emb R S R₁ S₁} {act : (ι → Mat R S) →ₗ[ℂ] Module.End ℂ M}
    {act₁ : (ι → Mat R₁ S₁) →ₗ[ℂ] Module.End ℂ M₁} {Λ : ι → Ix R S → ℂ} {f : M} (hM : HWMod act Λ f) {c c' : ι → ℂ}
    {D : M →ₗ[ℂ] M₁} (hD : IsPar m act act₁ c c' D) (hc : ∀ w, c w = Λ w (.inl m.i) + Λ w (.inr m.j)) (h0 : D f = 0) :
    D = 0 := by sorry
