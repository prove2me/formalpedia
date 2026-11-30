-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.exists_exhaust
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:23.924105+00:00
-- url     : https://prove2.me/submissions/13b07c95-bb56-4d84-8b38-18eba9a2481e

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
variable [SigmaCompactSpace X]
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution : ∃ U : ℕ → Set X, (∀ m, IsCompact (U m) ∧ IsOpen (U m)) ∧ ∀ x, ∃ m, x ∈ U m := by
  have hW : ∀ x : X, ∃ W : Set X, IsCompact W ∧ IsOpen W ∧ x ∈ W := by
    intro x
    obtain ⟨C, hC, hxC⟩ := exists_compact_mem_nhds x
    obtain ⟨V, hV, hxV, hVC⟩ :=
      loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 (interior_mem_nhds.2 hxC)
    exact ⟨V, hC.of_isClosed_subset hV.1 (hVC.trans interior_subset), hV.2, hxV⟩
  choose W hWc hWo hxW using hW
  have hU : ∀ m : ℕ, ∃ U : Set X, IsCompact U ∧ IsOpen U ∧ compactCovering X m ⊆ U := by
    intro m
    obtain ⟨t, ht⟩ := (isCompact_compactCovering X m).elim_finite_subcover W hWo
      (fun x _ => mem_iUnion.2 ⟨x, hxW x⟩)
    exact ⟨⋃ i ∈ t, W i, t.isCompact_biUnion (fun i _ => hWc i), isOpen_biUnion (fun i _ => hWo i), ht⟩
  choose U hUc hUo hKU using hU
  refine ⟨U, fun m => ⟨hUc m, hUo m⟩, fun x => ?_⟩
  obtain ⟨m, hm⟩ := exists_mem_compactCovering x
  exact ⟨m, hKU m hm⟩
end PositivityTheory.RgUd.TP.Loc.Psplit
