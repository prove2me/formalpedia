-- Prove2me | Theorems.hex_38.hex_04.Thm_GlobalTheory_ChernReg_JetSmooth_contDiffOn_chris
-- name    : GlobalTheory.ChernReg.JetSmooth.contDiffOn_chris
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:51:03.414618+00:00
-- url     : https://prove2.me/theorems/3804bc60-8297-5787-b16a-61daad9bb1d1
-- title:
--   Jet Smooth: cont Diff On chris
-- statement:
--   The Jet Smooth construction uses the cont Diff On chris property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L64-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L64-L73

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.JetSmooth
variable {d : ℕ}

theorem GlobalTheory.ChernReg.JetSmooth.contDiffOn_chris {U : Set (ReciprocityTheory.L2DbarEstimates.V d)} {b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsOpen U) (hb : ∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U) (hdet : ∀ v ∈ U, IsUnit (b v).det) :
    ContDiffOn ℝ ∞ (fun q : ReciprocityTheory.L2DbarEstimates.V d × ReciprocityTheory.L2DbarEstimates.V d => christoffel b q.1 q.2) (U ×ˢ Set.univ) := by sorry
