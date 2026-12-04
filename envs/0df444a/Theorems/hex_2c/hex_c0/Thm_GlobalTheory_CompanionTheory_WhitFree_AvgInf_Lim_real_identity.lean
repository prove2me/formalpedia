-- Prove2me | Theorems.hex_2c.hex_c0.Thm_GlobalTheory_CompanionTheory_WhitFree_AvgInf_Lim_real_identity
-- name    : GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.real_identity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:06:18.027126+00:00
-- url     : https://prove2.me/theorems/2cc0f521-5c73-5a5b-82a8-d53ab917b65e
-- title:
--   Lim: real identity
-- statement:
--   The Lim construction uses the real identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L296-L347
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DisintegrationAlongContinuousQuotientMap.lean#L296-L347

import Mathlib
import Definitions.hex_62.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSplitK
import Definitions.hex_05.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationAlongContinuousQuotientMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WhitFree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitFree GlobalTheory.CompanionTheory.WhitFree.AvgInf GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim
open Filter Topology
variable {V H Z : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
  [TopologicalSpace H] [T2Space H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure V} {ν : Measure H} {f : V → Z} {ι : H → Z} {q : V → H} {U : Set V} {m : H → Measure V}

theorem GlobalTheory.CompanionTheory.WhitFree.AvgInf.Lim.real_identity [IsFiniteMeasureOnCompacts ν] (hUm : MeasurableSet U)
    (hι : Function.Injective ι) (hf : ∀ X, ι (q X) = f X)
    (h : IsFibreFamily μ f ι U ν Set.univ m) (hq : Continuous q)
    {g : V → ℝ} (hgc : Continuous g) (hgs : HasCompactSupport g) (hgU : tsupport g ⊆ U)
    (hgμ : Integrable g μ) {s : H → ℝ} (hsc : Continuous s) (hss : HasCompactSupport s)
    (hs0 : ∀ y, 0 ≤ s y) :
    ∫ X, g X * s (q X) ∂μ = ∫ b, s b * ∫ X, g X ∂(m b) ∂ν := by sorry
