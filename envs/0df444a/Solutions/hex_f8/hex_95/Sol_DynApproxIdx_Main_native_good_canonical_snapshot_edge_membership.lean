-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_canonical_snapshot_edge_membership
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T13:10:17.122012+00:00
-- url     : https://prove2.me/submissions/abd84287-f471-4e87-b4a9-7d588f613007

import Definitions.hex_21.hex_58.Def_DynApproxIdx_Main_NativeGoodCanonicalSnapshotEdgeMembership
import Definitions.hex_62.hex_3f.Def_DynApproxIdx_Main_NativeParseLevelVocabularySnapshots
import Theorems.hex_a0.hex_e8.Thm_DynApproxIdx_Main_native_good_prepared_context_edge_snapshot

open DynApproxIdx.Main.NativeGoodCanonicalSnapshotEdgeMembership
open DynApproxIdx.Main.NativeParseLevelCanonicalVocabularySnapshots

theorem solution : Spec := by
  intro H xs snapshots decs names global j op i id hhold hj hid
  have hlevel := hhold j hj
  have hsnap : DynApproxIdx.Main.NativeParseLevelVocabularySnapshots.Holds
      H xs snapshots global := by
    intro k hk
    exact ⟨(hhold k hk).1, (hhold k hk).2.1⟩
  exact DynApproxIdx.Main.native_good_prepared_context_edge_snapshot H xs snapshots global j op
    (decs j) (names j) i id hsnap hj hlevel.2.2.1 hlevel.2.2.2 hid
