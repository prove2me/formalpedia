-- Prove2me | Theorems.hex_13.hex_10.Thm_GlobalTheory_CompanionTheory_CTFin_setIntegral_comp_addEquiv_of_fundamentalDomain
-- name    : GlobalTheory.CompanionTheory.CTFin.setIntegral_comp_addEquiv_of_fundamentalDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:42.943784+00:00
-- url     : https://prove2.me/theorems/13107acc-f682-5805-aea8-c7e23bbd8c3a
-- title:
--   CTFin: set Integral comp add Equiv of fundamental Domain
-- statement:
--   The CTFin construction uses the set Integral comp add Equiv of fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L17-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermLeviParabolicFormula.lean#L17-L63

import Mathlib
import Definitions.hex_30.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneMemGoodCT
import Definitions.hex_56.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspidalLieActionOfIsCuspForm
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.CompanionTheory.CTFin.setIntegral_comp_addEquiv_of_fundamentalDomain (Γ : AddSubgroup G) [Countable Γ] (μ : Measure G)
    [μ.IsAddHaarMeasure] (𝓕 : Set G) (h𝓕 : IsAddFundamentalDomain Γ 𝓕 μ) (hfin : μ 𝓕 < ⊤)
    (T : G ≃+ G) (hc : Continuous T) (hc' : Continuous T.symm) (hΓ : ∀ x, T x ∈ Γ ↔ x ∈ Γ)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : G → X)
    (hf : ∀ γ ∈ Γ, ∀ x, f (γ + x) = f x) : ∫ x in 𝓕, f (T x) ∂μ = ∫ x in 𝓕, f x ∂μ := by sorry
