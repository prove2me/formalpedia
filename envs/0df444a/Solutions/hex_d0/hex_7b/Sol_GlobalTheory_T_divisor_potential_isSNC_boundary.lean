-- Prove2me | solution 1 for GlobalTheory.T.divisor_potential_isSNC_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:13:57.455482+00:00
-- url     : https://prove2.me/submissions/944d1b43-8976-4cd5-9793-1826a7337071

import Mathlib
import Definitions.hex_01.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundary
import Mathlib
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPotentialPullback
import Definitions.hex_15.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorPotentialIsSNCBoundaryStatement
import Theorems.hex_56.hex_a1.Thm_GlobalTheory_DivSec_isSNC_divSec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (σ : F →+* ℂ) (m : ℕ) (C : Fin m → Closeds Y.X) (n : Fin m → Pts Y σ → ℝ) (hn : ∀ i, IsDivNorm (Y.an σ) (C i) (n i)) (B : FinHolAtlas Y.dim (Pts Y σ)), IsAlgAtlas B → (∀ y : Y.X, LSncAt Y.X C y) → IsSNC B (GlobalTheory.DivSec.divPot hn) (GlobalTheory.DivSec.divSec hn) (fun _ : Fin m => 1) (fun i => {z | LiesIn z (C i)}) := by
  first | exact @GlobalTheory.DivSec.isSNC_divSec | exact GlobalTheory.DivSec.isSNC_divSec | (intros; apply GlobalTheory.DivSec.isSNC_divSec <;> assumption)
end _root_.GlobalTheory.T
