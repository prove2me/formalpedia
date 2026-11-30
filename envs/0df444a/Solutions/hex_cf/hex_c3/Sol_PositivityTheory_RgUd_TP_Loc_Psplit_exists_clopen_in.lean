-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.exists_clopen_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:17:20.77229+00:00
-- url     : https://prove2.me/submissions/83cb2474-9725-4df3-9d7d-6999f158c659

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution {S A B : Set X} (hSc : IsCompact S) (hSo : IsOpen S) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) : ∃ W : Set X, IsClopen W ∧ W ⊆ S ∧ A ∩ S ⊆ W ∧ Disjoint W B := by
  have hK : IsCompact (A ∩ S) := hSc.inter_left hA
  have key : ∀ x ∈ A ∩ S, ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ S \ B := by
    intro x hx
    have hxo : x ∈ S \ B := ⟨hx.2, fun hb => disjoint_left.1 hAB hx.1 hb⟩
    exact loc_compact_Haus_tot_disc_of_zero_dim.mem_nhds_iff.1 ((hSo.sdiff hB).mem_nhds hxo)
  choose V hV using key
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : ↥(A ∩ S) => V x.1 x.2)
    (fun x => (hV x.1 x.2).1.isOpen) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hV x hx).2.1⟩)
  refine ⟨⋃ i ∈ t, V i.1 i.2, ?_, ?_, ht, ?_⟩
  · exact t.finite_toSet.isClopen_biUnion (fun i _ => (hV i.1 i.2).1)
  · exact iUnion₂_subset fun i _ => ((hV i.1 i.2).2.2).trans diff_subset
  · refine disjoint_left.2 fun y hy hyB => ?_
    obtain ⟨i, -, hyi⟩ := mem_iUnion₂.1 hy
    exact ((hV i.1 i.2).2.2 hyi).2 hyB
end PositivityTheory.RgUd.TP.Loc.Psplit
