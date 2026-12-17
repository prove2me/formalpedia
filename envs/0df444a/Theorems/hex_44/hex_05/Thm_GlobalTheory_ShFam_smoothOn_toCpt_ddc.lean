-- Prove2me | Theorems.hex_44.hex_05.Thm_GlobalTheory_ShFam_smoothOn_toCpt_ddc
-- name    : GlobalTheory.ShFam.smoothOn_toCpt_ddc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:05:35.834865+00:00
-- url     : https://prove2.me/theorems/440554fd-3f63-5c4f-976b-337bde651397
-- title:
--   Sh Fam: smooth On to Cpt ddc
-- statement:
--   The Sh Fam construction uses the smooth On to Cpt ddc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothPullbackToFrameDomain.lean#L44-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmoothPullbackToFrameDomain.lean#L44-L94

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_85.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcCompositionLeviFormStatement
import Definitions.hex_71.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvaluationHolomorphicOnFramesStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_20.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomain
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.ShFam.SmoothPull

theorem GlobalTheory.ShFam.smoothOn_toCpt_ddc : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (W : Set (CxPts (genStr s.T.Z) κ.σ₀)) (φ : CxPts (genStr s.T.Z) κ.σ₀ → ℝ), IsOpen W → (manifold s.T.Z κ.σ₀).SmoothOn W φ → IsOpen {v ∈ DomFlat D.what₂.Tau j (N - j) | s.toCpt L k (unflat v) ∈ W} ∧ ContDiffOn ℝ ∞ (fun v => φ (s.toCpt L k (unflat v))) {v ∈ DomFlat D.what₂.Tau j (N - j) | s.toCpt L k (unflat v) ∈ W} ∧ ∀ (c : AlgChart (genStr s.T.Z) κ.σ₀ S.Dw.dim), ∀ z ∈ DomI D.what₂.Tau j (N - j), s.toCpt L k z ∈ W → s.toCpt L k z ∈ c.e.source → ∀ ξ, ddc (φ ∘ s.toCpt L k) z ξ = ddcForm φ c (s.toCpt L k z) (fderiv ℂ (fun v => c.e (s.toCpt L k (unflat v))) (flat z) (flat ξ)).ofLp := by sorry
