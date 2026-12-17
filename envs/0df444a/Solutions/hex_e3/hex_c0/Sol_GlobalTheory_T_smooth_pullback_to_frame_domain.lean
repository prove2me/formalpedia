-- Prove2me | solution 1 for GlobalTheory.T.smooth_pullback_to_frame_domain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:31:09.168154+00:00
-- url     : https://prove2.me/submissions/75d32c80-f8a5-43f2-a545-467d94eea233

import Mathlib
import Definitions.hex_20.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomain
import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_6f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothPullbackToFrameDomainStatement
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_44.hex_05.Thm_GlobalTheory_ShFam_smoothOn_toCpt_ddc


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp) (W : Set (CxPts (genStr s.T.Z) κ.σ₀)) (φ : CxPts (genStr s.T.Z) κ.σ₀ → ℝ), IsOpen W → (manifold s.T.Z κ.σ₀).SmoothOn W φ → IsOpen {v ∈ DomFlat D.what₂.Tau j (N - j) | s.toCpt L k (unflat v) ∈ W} ∧ ContDiffOn ℝ ∞ (fun v => φ (s.toCpt L k (unflat v))) {v ∈ DomFlat D.what₂.Tau j (N - j) | s.toCpt L k (unflat v) ∈ W} ∧ ∀ (c : AlgChart (genStr s.T.Z) κ.σ₀ S.Dw.dim), ∀ z ∈ DomI D.what₂.Tau j (N - j), s.toCpt L k z ∈ W → s.toCpt L k z ∈ c.e.source → ∀ ξ, ddc (φ ∘ s.toCpt L k) z ξ = ddcForm φ c (s.toCpt L k z) (fderiv ℂ (fun v => c.e (s.toCpt L k (unflat v))) (flat z) (flat ξ)).ofLp := by
  first | exact @GlobalTheory.ShFam.smoothOn_toCpt_ddc | exact GlobalTheory.ShFam.smoothOn_toCpt_ddc | (intros; apply GlobalTheory.ShFam.smoothOn_toCpt_ddc <;> assumption)
end _root_.GlobalTheory.T
