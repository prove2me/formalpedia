-- Prove2me | Theorems.hex_12.hex_12.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_gram_riemann
-- name    : GlobalTheory.ShFam.ToroidalCompactificationData.hodge_gram_riemann
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:04:46.01389+00:00
-- url     : https://prove2.me/theorems/121212cc-7c76-5bf2-a4e7-efb2841e87b1
-- title:
--   Toroidal Compactification Data: hodge gram riemann
-- statement:
--   The Toroidal Compactification Data construction uses the hodge gram riemann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsHodgeFrameIff.lean#L114-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsIsHodgeFrameIff.lean#L114-L119

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HodgeGramEqRiemann
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.TrueGeo GlobalTheory.TrueCx
open scoped ContDiff
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
open GlobalTheory.ShFam.ToroidalCompactificationData
variable (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ)
variable {σ} {y : CxPts (genStr s.T.Z) σ}

theorem GlobalTheory.ShFam.ToroidalCompactificationData.hodge_gram_riemann (hσ : Formalism.L2.PjFree.GoodEmb κ.c σ) (W : UnfWit (s.U σ)) {i : Fin W.F.n}
    {P : (W.F.Di i).La →+ (Fin W.g → ℂ)} (hP : IsPeriod (W.F.Di i) (fun j => Formalism.L2.PjFree.relab κ.c σ (W.e j).1) P)
    {Hm : Matrix (Fin W.g) (Fin W.g) ℂ} (hH : IsRiem W.F i P Hm) {q : FrPt s.Xo κ.c (CAt σ)}
    {z : ∀ τ : D.host.E →+* ℂ, Fin (S.Dw.mult τ) → (Fin W.g → ℂ)} (hq : AnLie W.F i P q z) (τ : D.host.E →+* ℂ) :
    (x.hodge σ).gram (cxPt s.T.Z q) (cxFrame s.T.Z q) τ = (Real.pi : ℂ) • of fun b b' => hermForm Hm (z τ b') (z τ b) := by sorry
