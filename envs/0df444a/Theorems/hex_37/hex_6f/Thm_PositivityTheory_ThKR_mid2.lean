-- Prove2me | Theorems.hex_37.hex_6f.Thm_PositivityTheory_ThKR_mid2
-- name    : PositivityTheory.ThKR.mid2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:15:17.806291+00:00
-- url     : https://prove2.me/theorems/376f5294-9af0-5651-a17e-0705ee32a24b
-- title:
--   Th KR: mid2
-- statement:
--   The Th KR construction uses the mid2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SymplOfMem.lean#L152-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SymplOfMem.lean#L152-L242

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
variable {W β : Type} [Fintype W] [DecidableEq W] [Fintype β] [DecidableEq β]

theorem PositivityTheory.ThKR.mid2 (hL : LocalLift) (K : W → Matrix β β ℂ) (hK : ∀ w, (K w)ᴴ = K w) (hu : ∀ w, IsUnit (K w).det)
    (ρ : (W → Matrix β β ℂ) →ₐ[ℝ] Matrix (l ⊕ l) (l ⊕ l) ℝ) (hρ : ∀ g : SG K, ρ g.1.1 ∈ Matrix.symplecticGroup l ℝ)
    (A : HS K ρ →* (Sch l →L[ℂ] Sch l))
    (hA : ∀ (g : HS K ρ) (U : (Sch l →L[ℂ] Sch l)ˣ), Im (ρ g.1.1) U.1 → ∃ c : ℂ, A g = c • U.1)
    (hw : ∀ (T : Sch l →L[ℂ] ℂ) f, Continuous fun g => T (A g f)) :
    ∃ c : W → ℂ, ∀ (Z : W → Matrix β β ℂ) (γ : ℝ → SG K), (∀ t w, (γ t).1.1 w = NormedSpace.exp (t • Z w)) →
      ∃ h : ∀ t, (γ t).1 ∈ HS K ρ, ∀ (T : Sch l →L[ℂ] ℂ) f, HasDerivAt (fun t => T (A ⟨(γ t).1, h t⟩ f))
        (T (quad (ρ Z) f + (∑ w, c w * (Z w).trace) • f)) 0 := by sorry
