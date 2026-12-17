-- Prove2me | Theorems.hex_2d.hex_5d.Thm_GlobalTheory_ChernReg_JetSmooth_contDiffOn_inv_apply
-- name    : GlobalTheory.ChernReg.JetSmooth.contDiffOn_inv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:02:55.246483+00:00
-- url     : https://prove2.me/theorems/2d5da637-4d44-5d97-aecd-928f0d53f379
-- title:
--   Jet Smooth: cont Diff On inv apply
-- statement:
--   The Jet Smooth construction uses the cont Diff On inv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetContDiffOnAndHomogeneous.lean#L37-L50

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_77.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetContDiffOnAndHomogeneous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

theorem GlobalTheory.ChernReg.JetSmooth.contDiffOn_inv_apply {A : E → Matrix (Fin d) (Fin d) ℂ} {S : Set E}
    (hA : ∀ k l, ContDiffOn ℝ ∞ (fun z => A z k l) S) (hdet : ∀ z ∈ S, IsUnit (A z).det) (k l : Fin d) :
    ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ k l) S := by sorry
