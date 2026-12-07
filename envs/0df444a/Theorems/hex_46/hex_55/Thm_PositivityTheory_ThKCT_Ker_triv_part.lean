-- Prove2me | Theorems.hex_46.hex_55.Thm_PositivityTheory_ThKCT_Ker_triv_part
-- name    : PositivityTheory.ThKCT.Ker.triv_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:10:22.455095+00:00
-- url     : https://prove2.me/theorems/4655f92b-cefa-56a7-9dbb-09ecdbb7767d
-- title:
--   Ker: triv part
-- statement:
--   The Ker construction uses the triv part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L23-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/TwoExp.lean#L23-L47

import Definitions.hex_6f.hex_07.Def_Development_WeilBound_ThetaLifts_SmallCones_KerPol
import Definitions.hex_08.hex_de.Def_Development_WeilBound_ThetaLifts_SmallCones_TwoExp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT PositivityTheory.ThKCT.Ker
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKEst PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.Mix
open Matrix (vecMulVec)

theorem PositivityTheory.ThKCT.Ker.triv_part {A I₁ I₂ J₁ J₂ : Type} [AddCommGroup A] {e₁ : I₁ → A → ℂ} {e₂ : I₂ → A → ℂ} {c₁ : I₁ → ℂ} {c₂ : I₂ → ℂ}
    {j₁ : J₁ → I₁} {j₂ : J₂ → I₂} (i₁ : Function.Injective j₁) (i₂ : Function.Injective j₂)
    (m₁ : ∀ i a b, e₁ i (a + b) = e₁ i a * e₁ i b) (m₂ : ∀ i a b, e₂ i (a + b) = e₂ i a * e₂ i b)
    (l₁ : ∀ i a, ‖e₁ i a‖ ≤ 1) (l₂ : ∀ i a, ‖e₂ i a‖ ≤ 1) (t₁ : ∀ k a, e₁ (j₁ k) a = 1) (t₂ : ∀ k a, e₂ (j₂ k) a = 1)
    (n₁ : ∀ i ∉ Set.range j₁, ∃ a, e₁ i a ≠ 1) (n₂ : ∀ i ∉ Set.range j₂, ∃ a, e₂ i a ≠ 1) (s₁ : Summable c₁) (s₂ : Summable c₂)
    {S : A → ℂ} (h₁ : ∀ a, HasSum (fun i => c₁ i * e₁ i a) (S a)) (h₂ : ∀ a, HasSum (fun i => c₂ i * e₂ i a) (S a)) :
    ∑' k, c₁ (j₁ k) = ∑' k, c₂ (j₂ k) := by sorry
