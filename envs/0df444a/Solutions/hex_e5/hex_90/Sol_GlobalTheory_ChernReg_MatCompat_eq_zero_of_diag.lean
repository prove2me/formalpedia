-- Prove2me | solution 1 for GlobalTheory.ChernReg.MatCompat.eq_zero_of_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:31:35.294486+00:00
-- url     : https://prove2.me/submissions/a3328fdc-506c-45c3-91b4-92d7ff1b0946

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ed.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsExphOnEmpty
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartMatrixChangeOfCoordinates
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReg GlobalTheory.ChernReg.MatCompat
open Complex
variable {d : ℕ}
namespace GlobalTheory.ChernReg.MatCompat
theorem _root_.solution {E : Type} [AddCommGroup E] [Module ℂ E] (f : E → E → ℂ)
    (hadd : ∀ x y z, f (x + y) z = f x z + f y z) (hsmul : ∀ (c : ℂ) x z, f (c • x) z = c * f x z)
    (hadd' : ∀ x y z, f x (y + z) = f x y + f x z) (hsmul' : ∀ (c : ℂ) x z, f x (c • z) = starRingEnd ℂ c * f x z)
    (h0 : ∀ x, f x x = 0) (ξ ζ : E) : f ξ ζ = 0 := by
  have e (c : ℂ) : starRingEnd ℂ c * f ξ ζ + c * f ζ ξ = 0 := by
    have := h0 (ξ + c • ζ)
    rw [hadd, hadd', hadd', hsmul', hsmul, hsmul, hsmul', h0 ξ, h0 ζ] at this
    linear_combination this
  have e1 := e 1
  have eI := e I
  rw [map_one] at e1
  rw [conj_I] at eI
  linear_combination (1 / 2 : ℂ) * e1 + (I / 2) * eI + ((f ξ ζ - f ζ ξ) / 2) * I_mul_I
end GlobalTheory.ChernReg.MatCompat
