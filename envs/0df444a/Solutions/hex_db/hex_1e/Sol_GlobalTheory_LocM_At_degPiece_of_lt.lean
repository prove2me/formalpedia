-- Prove2me | solution 1 for GlobalTheory.LocM.At.degPiece_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:21:41.408238+00:00
-- url     : https://prove2.me/submissions/c0516846-d9a4-4eb7-82ee-ca3fe94868ac

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_fe.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GradedLineBundleExists
import Definitions.hex_d7.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVec
import Theorems.hex_78.hex_23.Thm_GlobalTheory_LocM_oneAt_eq_zero
import Theorems.hex_1c.hex_25.Thm_GlobalTheory_LocM_mult_embOf
import Theorems.hex_64.hex_87.Thm_GlobalTheory_LocM_At_expo_indWt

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory.LieMet GlobalTheory.Points
open GlobalTheory.GradedPieces
open GlobalTheory.CechPic (cls)
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p)
variable {k : Type} [Field k] (c : Curve k ct.YY.X) (τ : PsiT D) {i : ℕ}
namespace GlobalTheory.LocM.At
theorem _root_.solution (h₁ : j < i) (h₂ : i ≤ N) :
    ct.degPiece c τ i = -c.degStep ct.hasDR (conjEmb (embOf D τ)) (N - i) := by
  rw [degPiece, expo_indWt _ _ (by omega) h₂, oneAt_eq_zero (σ := embOf D τ) (by rw [mult_embOf]; omega), zero_sub,
    Curve.degStep, map_neg]
end GlobalTheory.LocM.At
