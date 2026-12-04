-- Prove2me | Theorems.hex_47.hex_25.Thm_PositivityTheory_CW_SlopeLimitConstant_tendsto_key
-- name    : PositivityTheory.CW.SlopeLimitConstant.tendsto_key
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:15.751477+00:00
-- url     : https://prove2.me/theorems/4725353a-d4c7-51cd-8666-6b91d85c1296
-- title:
--   Slope Limit Constant: tendsto key
-- statement:
--   The Slope Limit Constant construction uses the tendsto key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/TendstoPiZero.lean#L121-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/TendstoPiZero.lean#L121-L160

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_19.hex_e2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_TendstoPiZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum
open scoped Topology
open PositivityTheory PositivityTheory.CW
open PositivityTheory.CW.SlopeLimitConstant
variable {n : ℕ}

theorem PositivityTheory.CW.SlopeLimitConstant.tendsto_key {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Mx n → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] {p : ℕ → Seminorm ℂ E} {π dπ : Mx n → (E →L[ℂ] E)} (hπ : IsSmoothModRep ε p π dπ)
    (hSD : SobDiff ε σ) {T : H →ₗ[ℂ] E} (hT : SobBdOn ε σ (Sm ε σ) p T) {X : Mx n} (hX : X ∈ lieSet ε)
    (hc : ∀ w, Sm ε σ w → T (dRep σ X w) = dπ X (T w)) {w : H} (hw : Sm ε σ w) :
    Tendsto (fun h : ℝ => ((h : ℂ)⁻¹) •
      (π (NormedSpace.exp ((-h) • X)) (T (σ (NormedSpace.exp (h • X)) w)) - T w)) (𝓝[≠] 0) (𝓝 0) := by sorry
