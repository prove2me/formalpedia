-- Prove2me | Theorems.hex_38.hex_7c.Thm_GlobalTheory_FockDensity_dense_vec
-- name    : GlobalTheory.FockDensity.dense_vec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:00:28.886371+00:00
-- url     : https://prove2.me/theorems/387c3695-af1a-5c6a-b1b2-b7662f8a4dcd
-- title:
--   Fock Density: dense vec
-- statement:
--   The Fock Density construction uses the dense vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsOverVacuaDenseThetaFunctions.lean#L414-L435
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockVectorsOverVacuaDenseThetaFunctions.lean#L414-L435

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_3a.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_LowVanishFockOfLowVanish
import Definitions.hex_fa.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralEqOfNorms
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FderivCompress
import Definitions.hex_45.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeisenbergSmoothVectorDerivativeCalculus
import Definitions.hex_fe.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfPderivStable
import Definitions.hex_1b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormCreationAnnihilationWordLeNumberOperatorPowStatement
import Definitions.hex_fa.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylNumberOperatorCommutationStatement
import Definitions.hex_89.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PowSubCreationVacuumFockBoundStatement
import Definitions.hex_b0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroAtOneOfIteratedDerivsVanishOfGrowthStatement
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VacuumProjectorRangeAnnihilatedStatement
import Definitions.hex_35.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEuclideanCoordsHermitianCartanInvolutionStatement
import Definitions.hex_74.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFramesStatement
import Definitions.hex_9c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVectorsOverVacuaDenseThetaFunctions
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDensity
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.Size GlobalTheory.ChainFr GlobalTheory.FockCompare GlobalTheory.OrientedHeis
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ Formalism.L2.Theta.AE D} {ψ : AddChar (AF D.host.F) ℂ} {V W : HSp D}
variable (h : Chart θ σ) (hψ : IsStdChar D ψ (-1))
include h

theorem GlobalTheory.FockDensity.dense_vec (A : Fr V) (B : Fr W) {U : AddSubgroup (WO V W)} (hU : IsOpen (U : Set (WO V W)))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (Φ : BB ψ V W →L[ℂ] H)
    (hΦ : ∀ w G, ‖Φ (rhoB hψ w G)‖ = ‖Φ G‖) {ι : Type} [Fintype ι] (u : ι → Ix V W → ℂ) (d : ℕ) {f : BB ψ V W}
    (hf : f ∈ (thetaLevel ψ V W U).comap (coeL ψ V W)) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ g ∈ (fockSpan ψ θ A B U).comap (coeL ψ V W), g ∈ (thetaLevel ψ V W U).comap (coeL ψ V W) ∧
      wordSum (fun i => dH (rhoV hψ σ V W) (u i)) (fun x => ‖Φ x‖ₑ) d (f - g) < δ := by sorry
