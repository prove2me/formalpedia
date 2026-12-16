-- Prove2me | solution 1 for GlobalTheory.TorusRenumber.pre_isAH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:19:27.369528+00:00
-- url     : https://prove2.me/submissions/e0206d59-a921-4758-814d-311f7f40fffa

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusPointPermutationSign
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
  IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds (IsClassZetaVals)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (IsDefSum polydisc defCoord cWt)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TorusRenumber
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
namespace GlobalTheory.TorusRenumber
theorem _root_.solution (u : HolUnif A L g) (T : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ))
    (Hm Hm' : Matrix (Fin g) (Fin g) ℂ) (χ : u.Λ → ℂ) (h : u.IsAH Hm χ) (hH : Hm'.IsHermitian)
    (hT : ∀ z l, T z ⬝ᵥ Hm.mulVec (star (T l)) = z ⬝ᵥ Hm'.mulVec (star l)) :
    (pre u T).IsAH Hm' (fun l ↦ χ ⟨T l, l.2⟩) := by
  obtain ⟨-, hpos, hχ, hfr⟩ := h
  refine ⟨hH, fun z hz ↦ ?_, fun l ↦ hχ _, fun l i z hz ↦ ?_⟩
  · rw [← hT]
    exact hpos _ (fun h0 ↦ hz (T.injective (by rw [h0, map_zero])))
  · have := hfr ⟨T l, l.2⟩ i (T z) hz
    change u.fr i (T z) = _ * _ * u.fr i (T (z + l))
    rw [this, hT, hT, map_add]
end GlobalTheory.TorusRenumber
