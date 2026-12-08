-- Prove2me | solution 1 for GlobalTheory.LocMod.TransLaw.uInv_colMx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T01:49:39.482298+00:00
-- url     : https://prove2.me/submissions/32847667-44b9-44ed-bb4b-c06836edee2d

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_LocMod_TransLaw_gram_colMx
import Theorems.hex_db.hex_d5.Thm_GlobalTheory_LocMod_TransLaw_pairS_colMx
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bc.hex_2e.Thm_GlobalTheory_UniIndexPrime_mem_uniSub
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {T : HSp D} {ρ : ℕ} (X : Matrix (Fin T.rank) (Fin ρ) D.host.E) {Y : Type} [Fintype Y] [DecidableEq Y]
  (FT : Frame k T.rank Y) (r : Y) (i : Fin ρ) (b : k)
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution (h : ∀ m : Fin ρ, m < i → pairVal p FT X r m = 0) :
    GlobalTheory.FinPl.UInv T (rat X) (colMx p FT r i b) := by
  intro u
  obtain ⟨hu0, hu1⟩ := (GlobalTheory.UniIndexPrime.mem_uniSub _).1 u.2
  rw [pairS_colMx]
  have h1 : pairS T (rat X ⬝ u.1.1) (colMx p FT r i b) =
      ∑ m, ∑ m', (adj (colMx p FT r i b) ⬝ (gA T ⬝ rat X)) m m' * u.1.1 m' m := by
    change (adj (colMx p FT r i b) ⬝ (gA T ⬝ (rat X ⬝ u.1.1))).trace = _
    rw [← Matrix.mul_assoc (gA T), ← Matrix.mul_assoc (adj _)]
    rfl
  refine h1.trans ?_
  rw [Finset.sum_eq_single i (fun m _ hm => Finset.sum_eq_zero fun m' _ => by rw [gram_colMx, if_neg hm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single i (fun m _ hm => ?_) (fun h => absurd (Finset.mem_univ _) h), hu1, mul_one, gram_colMx, if_pos rfl]
  rcases lt_or_gt_of_ne hm with hm | hm
  · rw [gram_colMx, if_pos rfl, h m hm, mul_zero, map_zero, map_zero, zero_mul]
  · rw [hu0 m i hm, mul_zero]
end GlobalTheory.LocMod.TransLaw
