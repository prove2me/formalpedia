-- Prove2me | Theorems.hex_32.hex_f7.Thm_PositivityTheory_ThKR_scalar_lie
-- name    : PositivityTheory.ThKR.scalar_lie
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:15:26.123039+00:00
-- url     : https://prove2.me/theorems/32f78028-4173-5596-a4c9-ce3032574caf
-- title:
--   Th KR: scalar lie
-- statement:
--   The Th KR construction uses the scalar lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SymplOfMem.lean#L26-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SymplOfMem.lean#L26-L145

import Mathlib
import Definitions.hex_51.hex_66.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLieG
import Definitions.hex_f7.hex_f0.Def_Development_WeilBound_ThetaLifts_Reductions_RealSmulL2Coe
import Definitions.hex_d6.hex_00.Def_Development_WeilBound_ThetaLifts_Reductions_SymplOfMem
import Theorems.hex_61.hex_96.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_quad
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKR
open Complex Matrix Filter Topology GlobalTheory.RealWeil PositivityTheory.RL PositivityTheory.RL.Up
variable {l : Type} [Fintype l] [DecidableEq l]

theorem PositivityTheory.ThKR.scalar_lie {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    (hL : LocalLift) (𝔤 : Submodule ℝ 𝔸) (hAd : ∀ Z ∈ 𝔤, ∀ Y ∈ 𝔤, NormedSpace.exp Z * Y * NormedSpace.exp (-Z) ∈ 𝔤)
    (ρ : 𝔸 →ₐ[ℝ] Matrix (l ⊕ l) (l ⊕ l) ℝ)
    (hexp : ∀ (Z : 𝔸) (t : ℝ), ρ (NormedSpace.exp (t • Z)) = NormedSpace.exp (t • ρ Z))
    (S : Subgroup 𝔸ˣ) (hS : ∀ Z ∈ 𝔤, expU Z ∈ S) (hρ : ∀ g : S, ρ g.1.1 ∈ Matrix.symplecticGroup l ℝ)
    (A : S →* (Sch l →L[ℂ] Sch l)) (hU : ∀ g : S, ∃ U : (Sch l →L[ℂ] Sch l)ˣ, Im (ρ g.1.1) U.1)
    (hA : ∀ (g : S) (U : (Sch l →L[ℂ] Sch l)ˣ), Im (ρ g.1.1) U.1 → ∃ c : ℂ, A g = c • U.1)
    (hw : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun g => T (A g f)) :
    ∃ ζ : 𝔸 →ₗ[ℝ] ℂ, (∀ Z (h : Z ∈ 𝔤) (T : Sch l →L[ℂ] ℂ) f,
        HasDerivAt (fun t : ℝ => T (A ⟨expU (t • Z), hS _ (𝔤.smul_mem t h)⟩ f)) (T (quad (ρ Z) f + ζ Z • f)) 0) ∧
      ∀ X ∈ 𝔤, ∀ Y ∈ 𝔤, ζ (X * Y - Y * X) = 0 := by sorry
