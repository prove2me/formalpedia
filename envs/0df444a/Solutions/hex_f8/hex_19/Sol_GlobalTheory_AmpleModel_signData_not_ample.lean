-- Prove2me | solution 1 for GlobalTheory.AmpleModel.signData_not_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:11:49.200266+00:00
-- url     : https://prove2.me/submissions/39f0947b-247e-4679-bf9b-398e7791b218

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Theorems.hex_60.hex_fd.Thm_GlobalTheory_nonzeroLocus_powSecMk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AmpleModel
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LBGerm GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}}
variable (K : Type) [Field K] (N : ℕ)
namespace GlobalTheory.AmpleModel
theorem _root_.solution : ¬ IsAmpleLB (signData (Sp ℚ)) ∧ ¬ IsGenerated (signData (Sp ℚ)) ∧
    ∃ s : (lbPow (signData (Sp ℚ)) 2).Sec, nonzeroLocus s = ⊤ ∧ IsAffineOpen (nonzeroLocus s) := by
  have h : ¬ (signData (Sp ℚ)).IsLB := fun h => by
    have e := congrArg Units.val (h.g_self PUnit.unit)
    change resG (Sp ℚ) (le_inf le_rfl le_rfl : (⊤ : (Sp ℚ).Opens) ≤ ⊤ ⊓ ⊤) (-1) = 1 at e
    rw [map_neg, map_one] at e
    have e2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℚ)).hom.hom e
    rw [map_neg, map_one] at e2
    norm_num at e2
  let s : (lbPow (signData (Sp ℚ)) 2).Sec := powSecMk 2 (fun _ => 1) fun _ _ => by
    rw [map_one, map_one, mul_one]
    exact (neg_one_sq).symm
  have hs : nonzeroLocus s = ⊤ := by
    rw [nonzeroLocus_powSecMk]
    exact top_le_iff.1 (le_iSup_of_le PUnit.unit ((Sp ℚ).basicOpen_one (U := ⊤)).ge)
  exact ⟨fun h' => h h'.isLB, fun h' => h h'.isLB, s, hs, hs ▸ isAffineOpen_top _⟩
end GlobalTheory.AmpleModel
