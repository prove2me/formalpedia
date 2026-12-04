-- Prove2me | Theorems.hex_3d.hex_92.Thm_PositivityTheory_SiegelWeilFormula_Afc_cNA_pres
-- name    : PositivityTheory.SiegelWeilFormula.Afc.cNA_pres
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:59:21.45162+00:00
-- url     : https://prove2.me/theorems/3d921020-aef8-509d-927d-db3f1c93dc5b
-- title:
--   Afc: c NA pres
-- statement:
--   The Afc construction uses the c NA pres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L232-L271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L232-L271

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Afc.cNA_pres (hσ : ∀ a, σ (σ a) = a) {b : GL (Fin n ⊕ Fin n) E} (hb : IsFrame2 σ Y b) {lam : Measure (nA σ Y b)}
    {𝓖 : Set (nA σ Y b)} (hlam : lam.IsAddHaarMeasure) (h𝓖 : IsAddFundamentalDomain (nF σ Y b) 𝓖 lam) (h1 : lam 𝓖 = 1)
    (τ : nA σ Y b ≃ₜ+ nA σ Y b) (hτ : ∀ γ : nA σ Y b, γ ∈ nF σ Y b → τ γ ∈ nF σ Y b)
    (hτ' : ∀ γ : nA σ Y b, γ ∈ nF σ Y b → τ.symm γ ∈ nF σ Y b) :
    MeasurePreserving τ lam lam ∧ IsAddFundamentalDomain (nF σ Y b) (τ '' 𝓖) lam := by sorry
