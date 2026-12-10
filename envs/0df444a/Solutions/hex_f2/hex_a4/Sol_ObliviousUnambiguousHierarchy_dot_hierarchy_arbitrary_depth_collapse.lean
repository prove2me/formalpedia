-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.dot_hierarchy_arbitrary_depth_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:38:34.771971+00:00
-- url     : https://prove2.me/submissions/8de6360c-d42f-4ca1-8849-714ea24ef2a9

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E
import Theorems.hex_58.hex_61.Thm_ObliviousUnambiguousHierarchy_existsOUPos_coOUP_sub_oup
import Theorems.hex_6f.hex_5c.Thm_ObliviousUnambiguousHierarchy_existsOUPos_oup_sub_oup
import Theorems.hex_ba.hex_f0.Thm_ObliviousUnambiguousHierarchy_forallOUPos_oup_and_coOUP_sub_coOUP

open ObliviousUnambiguousHierarchy

theorem solution (B : VerifierBase) (C : Lang → Prop)
    (hBase : ∀ L, C L → InOUP B L ∨ InCoOUP B L) :
    ∀ (qs : List Bool) (L : Lang),
      DotChainPos B qs C L →
        (InOUP B L ∨ InCoOUP B L) ∧
        (∀ rest, qs = true :: rest → InOUP B L) ∧
        (∀ rest, qs = false :: rest → InCoOUP B L) := by
  intro qs
  induction qs with
  | nil =>
      intro L hL
      exact ⟨hBase L hL, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | cons q rest ih =>
      cases q
      · -- q = false (ForallOUPos)
        intro L hL
        rcases hL with ⟨p, M, w, hp, hp_pos, hMneg, hwlen, hcomp, hsound⟩
        have hM_or : InOUP B (fun z => ¬M z) ∨ InCoOUP B (fun z => ¬M z) := (ih (fun z => ¬M z) hMneg).1
        have hCo : InCoOUP B L := by
          cases hM_or with
          | inl hIn => exact (forallOUPos_oup_and_coOUP_sub_coOUP B).1 L ⟨p, M, w, hp, hp_pos, hIn, hwlen, hcomp, hsound⟩
          | inr hCoM => exact (forallOUPos_oup_and_coOUP_sub_coOUP B).2 L ⟨p, M, w, hp, hp_pos, hCoM, hwlen, hcomp, hsound⟩
        exact ⟨Or.inr hCo, (fun _ h => by cases h), (fun _ _ => hCo)⟩
      · -- q = true (ExistsOUPos)
        intro L hL
        rcases hL with ⟨p, M, w, hp, hp_pos, hM, hwlen, hcomp, hsound⟩
        have hM_or : InOUP B M ∨ InCoOUP B M := (ih M hM).1
        have hOup : InOUP B L := by
          cases hM_or with
          | inl hIn => exact existsOUPos_oup_sub_oup B ⟨p, M, w, hp, hp_pos, hIn, hwlen, hcomp, hsound⟩
          | inr hCoM => exact existsOUPos_coOUP_sub_oup B ⟨p, M, w, hp, hp_pos, hCoM, hwlen, hcomp, hsound⟩
        exact ⟨Or.inl hOup, (fun _ _ => hOup), (fun _ h => by cases h)⟩
