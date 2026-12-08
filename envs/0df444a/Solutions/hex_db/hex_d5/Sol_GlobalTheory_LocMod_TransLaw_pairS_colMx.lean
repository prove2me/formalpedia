-- Prove2me | solution 1 for GlobalTheory.LocMod.TransLaw.pairS_colMx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:06:55.238793+00:00
-- url     : https://prove2.me/submissions/5841ea5d-68ea-4957-959a-8f37d5d348bf

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_LocMod_TransLaw_gram_colMx
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
theorem _root_.solution : pairS T (rat X) (colMx p FT r i b) = cA D (p.ι (b * pairVal p FT X r i)) := by
  change ∑ m, (adj (colMx p FT r i b) ⬝ (gA T ⬝ rat X)) m m = _
  rw [Finset.sum_eq_single i (fun m _ hm => (gram_colMx p X FT r i b m m).trans (if_neg hm)) (fun h => absurd (Finset.mem_univ _) h)]
  exact (gram_colMx p X FT r i b i i).trans (if_pos rfl)
end GlobalTheory.LocMod.TransLaw
