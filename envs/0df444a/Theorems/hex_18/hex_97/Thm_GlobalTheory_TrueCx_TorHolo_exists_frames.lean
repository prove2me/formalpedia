-- Prove2me | Theorems.hex_18.hex_97.Thm_GlobalTheory_TrueCx_TorHolo_exists_frames
-- name    : GlobalTheory.TrueCx.TorHolo.exists_frames
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:52:56.967214+00:00
-- url     : https://prove2.me/theorems/18979832-4127-5d6d-9819-b8f80b699c2b
-- title:
--   Tor Holo: exists frames
-- statement:
--   The Tor Holo construction uses the exists frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHolToOfOpenImmersion.lean#L167-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsHolToOfOpenImmersion.lean#L167-L208

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVecC
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_66.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPair
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo Formalism.L2.PjFree
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.LieMet GlobalTheory.CxPts GlobalTheory.TrueCx
open GlobalTheory.AllWt (Psi)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrueCx GlobalTheory.TrueCx.TorHolo
open GlobalTheory.TorsionHolomorphic ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r j : ℕ} {Tau : Type}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (X : Data E r) {B : Set W}
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  (Y : Model Xo c (RingHom.id c.F)) {σ : c.F →+* ℂ} {U : Unf Xo c σ r}

theorem GlobalTheory.TrueCx.TorHolo.exists_frames (hU : IsUnf U) (hσ : GoodEmb c σ) (k : U.Comp) {n : ℕ} {B : Set (Fin n → ℂ)}
    {w : (Fin n → ℂ) → TorPts Y σ} (hw : IsHolTo B fun b => (w b).1) {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B)
    (x₀ : (U.X k).dom) (h0 : w b₀ = torPt Y (U.un k x₀)) :
    ∃ (B₁ : Set (Fin n → ℂ)) (x : (Fin n → ℂ) → Frame (U.X k).Ψ r), IsOpen B₁ ∧ b₀ ∈ B₁ ∧ DifferentiableOn ℂ x B₁ ∧
      ∀ b ∈ B₁, ∃ h : x b ∈ (U.X k).dom, torPt Y (U.un k ⟨_, h⟩) = w b := by sorry
