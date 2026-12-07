-- Prove2me | Theorems.hex_06.hex_2b.Thm_GlobalTheory_GridJoin_ColIt_exists_isIntw
-- name    : GlobalTheory.GridJoin.ColIt.exists_isIntw
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:39:37.154482+00:00
-- url     : https://prove2.me/theorems/062bd364-d9c2-58a5-b83c-374d812185c3
-- title:
--   Col It: exists is Intw
-- statement:
--   The Col It construction uses the exists is Intw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsColIntertwiner.lean#L27-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsColIntertwiner.lean#L27-L100

import Mathlib
import Definitions.hex_d5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NodeAgree
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_52.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealIntertwinerOfCompactGroupIntertwiner
import Definitions.hex_fc.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLastStepRealIntertwiner
import Definitions.hex_f0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfExpMulZero
import Definitions.hex_5e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHoweDualityIntertwinerUnitaryPairLocalStatement
import Definitions.hex_1d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridRowRealParameterSuccAllPlusLowestWeightsStatement
import Definitions.hex_11.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsColIntertwiner
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.CompactHowe
noncomputable section
open GlobalTheory GlobalTheory.GridJoin GlobalTheory.GridJoin.ColIt
open GlobalTheory.CompactIntertwiner

theorem GlobalTheory.GridJoin.ColIt.exists_isIntw {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar} {σ Xs : Type} [Finite σ]
    (θ : InfFam D) (M : DSModel V S) (M' : DSModel W S')
    (I : MvPolynomial σ ℂ →ₗ[ℂ] (⨂[ℂ] τ, M'.H τ) →ₗ[ℂ] ⨂[ℂ] τ, M.H τ)
    (ρ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ → MvPolynomial σ ℂ → MvPolynomial σ ℂ)
    (ρ' : D.what₂.Tau → Matrix (Fin W.rank) (Fin W.rank) ℂ → MvPolynomial σ ℂ → MvPolynomial σ ℂ)
    (hθ : IsInfFam θ) (hM : ∀ τ, FiniteDimensional ℂ (M.H τ) ∧ M.sm τ = ⊤)
    (hM' : ∀ τ, FiniteDimensional ℂ (M'.H τ) ∧ M'.sm τ = ⊤) (hI : I ≠ 0)
    (hd : ∀ τ g φ, (ρ τ g φ).totalDegree ≤ φ.totalDegree) (hd' : ∀ τ h φ, (ρ' τ h φ).totalDegree ≤ φ.totalDegree)
    (hρ : ∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ φ x, I (ρ τ g φ) x = actT M τ g (I φ x))
    (hρ' : ∀ τ, ∀ h ∈ Formalism.QuantumDeterminants.UH (gramAt D W τ), ∀ φ x, I (ρ' τ h φ) (actT M' τ h x) = I φ x) :
    ∃ It : MvPolynomial σ ℂ →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M, ∀ (ω : GA D V × GA D W →* Module.End ℂ (Xs → ℂ))
      (pt : MvPolynomial σ ℂ →ₗ[ℂ] (Xs → ℂ)), Function.Injective pt →
      (∀ τ, ∀ g ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ), ∀ φ, ω (atTau θ V τ g, 1) (pt φ) = pt (ρ τ g φ)) →
      (∀ τ, ∀ h ∈ Formalism.QuantumDeterminants.UH (gramAt D W τ), ∀ φ, ω (1, atTau θ W τ h) (pt φ) = pt (ρ' τ h φ)) →
      GlobalTheory.Grid.IsIntw θ M M' ω pt It := by sorry
