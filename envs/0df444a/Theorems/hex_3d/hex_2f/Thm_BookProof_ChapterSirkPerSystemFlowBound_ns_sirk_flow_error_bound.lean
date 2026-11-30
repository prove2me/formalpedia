-- Prove2me | Theorems.hex_3d.hex_2f.Thm_BookProof_ChapterSirkPerSystemFlowBound_ns_sirk_flow_error_bound
-- name    : BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-05T19:43:13.284201+00:00
-- url     : https://prove2.me/theorems/3d2f4b69-5886-4fee-a944-61f3a2a7744a
-- title:
--   `BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound` (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (b : HilbertBasis ℕ ℂ (L2I Vel)) (γ : ℕ → ℂ) (hγ : ∀ j, (γ...
-- statement:
--   Prove the following Lean 4 theorem from `ChapterSirkPerSystemFlowBound`.
--
--   `BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound` (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ) (b : HilbertBasis ℕ ℂ (L2I Vel)) (γ : ℕ → ℂ) (hγ : ∀ j, (γ j).im ≠ 0) : ∃ (Dom : Submodule ℂ (L2I Vel)) (G : Dom →ₗ[ℂ] L2I Vel) (X : ℕ → L2I Vel →L[ℂ] L2I Vel), IsSelfAdjointExtension (velCore A c) G ∧ (∀ j, IsShiftInvertC G (γ j) (X j)) ∧ (∀ j, numRange (X j) ⊆ Metric.closedBall (0 : ℂ) |(γ j).im|⁻¹) ∧ ∀ (j m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2I Vel) (s : RationalScheme (L2I Vel) (EuclideanSpace ℂ (Fin m))) (C Dmin h : ℝ), IsSirkScheme (X j) V (Metric.closedBall (0 : ℂ) |(γ j).im|⁻¹) C Dmin h m s → ∀ (flow : L2I Vel →L[ℂ] L2I Vel), flow = s.psiX → ∀ v : L2I Vel, V (V.adjoint v) = v → ‖flow v - sirkApprox V s.psiB v‖ ≤ sirkBound C Dmin h ‖v‖ m
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound`.

-- Generated from ChapterSirkPerSystemFlowBound.lean — theorem BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound
import Definitions.hex_05.hex_ca.Def_ChapterSirkSpectralGeometry
import Definitions.hex_ba.hex_b2.Def_ChapterSirkPerSystem
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_a2.hex_2b.Def_ChapterNavierStokesDeficiency
import Definitions.hex_4f.hex_ee.Def_ChapterNavierStokesDiffHashimoto
import Definitions.hex_59.hex_de.Def_ChapterNavierStokesDifferentialL2
import Definitions.hex_0b.hex_ab.Def_ChapterNavierStokesLagrangianEsa
import Definitions.hex_58.hex_3f.Def_ChapterNavierStokesLagrangianKatoRellich
import Mathlib
import Definitions.hex_9c.hex_3d.Def_ChapterSirkPerSystemFlowBound
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Definitions.hex_2d.hex_ef.Def_ChapterH9
import Definitions.hex_33.hex_c4.Def_ChapterHashimotoComplexShifts
import Definitions.hex_4a.hex_79.Def_ChapterNavierStokesEsa
import Definitions.hex_e3.hex_f6.Def_ChapterNavierStokesHashimoto
import Definitions.hex_33.hex_65.Def_ChapterNavierStokesIkebeKato
import Definitions.hex_43.hex_2b.Def_ChapterNavierStokesThreeComponent
import Definitions.hex_f5.hex_da.Def_ChapterSirkEndToEnd
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_9c.hex_3d.Def_ChapterSirkPerSystemFlowBound
open BookProof.EsaClosure
open BookProof.ChapterH4
open BookProof.ChapterH6
open BookProof.ChapterH9
open BookProof.HashimotoShiftInvert
open BookProof.NavierStokesFlow.NSHashimoto
open BookProof.NavierStokesFlow.IkebeKato
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.ChapterSirkEndToEnd
open BookProof.ChapterSirkPerSystemFlowBound


noncomputable section

open Filter Topology


open BookProof.ChapterH4 BookProof.ChapterH6 BookProof.ChapterH9
open BookProof.ChapterSirkEndToEnd BookProof.ChapterSirkSpectralGeometry
open BookProof.ChapterSirkPerSystem
open BookProof.HashimotoShiftInvert BookProof.FarisLavine BookProof.EsaClosure
open BookProof.YangMillsFriedrichs BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.Starobinsky
open BookProof.NavierStokesFlow BookProof.NavierStokesFlow.LpNat
open BookProof.NavierStokesFlow.ThreeComponent
open BookProof.NavierStokesFlow.IkebeKato BookProof.NavierStokesFlow.NSHashimoto
open BookProof.NavierStokesFlow.DiffHashimoto BookProof.NavierStokesFlow.DifferentialL2
open BookProof.NavierStokesFlow.LagrangianEsa BookProof.NavierStokesFlow.LagrangianKatoRellich

variable {E G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem BookProof.ChapterSirkPerSystemFlowBound.ns_sirk_flow_error_bound (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Fin 3 → ℝ)
    (b : HilbertBasis ℕ ℂ (L2I Vel)) (γ : ℕ → ℂ) (hγ : ∀ j, (γ j).im ≠ 0) :
    ∃ (Dom : Submodule ℂ (L2I Vel)) (G : Dom →ₗ[ℂ] L2I Vel)
      (X : ℕ → L2I Vel →L[ℂ] L2I Vel),
      IsSelfAdjointExtension (velCore A c) G ∧
      (∀ j, IsShiftInvertC G (γ j) (X j)) ∧
      (∀ j, numRange (X j) ⊆ Metric.closedBall (0 : ℂ) |(γ j).im|⁻¹) ∧
      ∀ (j m : ℕ) (V : EuclideanSpace ℂ (Fin m) →L[ℂ] L2I Vel)
        (s : RationalScheme (L2I Vel) (EuclideanSpace ℂ (Fin m))) (C Dmin h : ℝ),
        IsSirkScheme (X j) V (Metric.closedBall (0 : ℂ) |(γ j).im|⁻¹) C Dmin h m s →
        ∀ (flow : L2I Vel →L[ℂ] L2I Vel), flow = s.psiX →
        ∀ v : L2I Vel, V (V.adjoint v) = v →
          ‖flow v - sirkApprox V s.psiB v‖ ≤ sirkBound C Dmin h ‖v‖ m := by sorry
