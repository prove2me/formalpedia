-- Prove2me | solution 1 for SPGT.S9.maximal_striation_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:20:58.181715+00:00
-- url     : https://prove2.me/submissions/125c4ff0-b61b-42a1-81fb-d7da1c714494

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_66.hex_5b.Thm_SPGT_S9_striation_of_degenerate

open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph StrongPerfectGraph.DoubleSplit

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : IsBerge G) (hA : Appears (⊤ : SimpleGraph (Fin 4)) G)
    (hdeg : ¬ HasNondegenerateAppearance (⊤ : SimpleGraph (Fin 4)) G) :
    ∃ L : Striation V, IsMaximalStriation G L := by
  obtain ⟨L0, hL0⟩ := SPGT.S9.striation_of_degenerate G hA hdeg
  let S : Set ℕ := {k | ∃ L : Striation V, IsStriation G L ∧ L.verts.ncard = k}
  have hne : S.Nonempty := ⟨_, L0, hL0, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, by
    rintro k ⟨L, -, rfl⟩
    rw [← Nat.card_eq_fintype_card]; exact Set.ncard_le_card _⟩
  obtain ⟨L, hL, hk⟩ := Nat.sSup_mem hne hbdd
  refine ⟨L, hL, fun L' hL' hsub => ?_⟩
  have h1 : L.verts.ncard < L'.verts.ncard := Set.ncard_lt_ncard hsub (Set.toFinite _)
  have h2 : L'.verts.ncard ≤ sSup S := le_csSup hbdd ⟨L', hL', rfl⟩
  omega
