-- Prove2me | Theorems.hex_23.hex_8f.Thm_GlobalTheory_PrimLift_SphericalEisensteinCover_mem_graph_iff
-- name    : GlobalTheory.PrimLift.SphericalEisensteinCover.mem_graph_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:06.432253+00:00
-- url     : https://prove2.me/theorems/238f7fdf-0f06-4f96-a5c3-39ca862b23a1
-- title:
--   Spherical Eisenstein Cover: mem graph iff
-- statement:
--   The Spherical Eisenstein Cover construction uses the mem graph iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMap.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleSpaceCoveringMap.lean#L9-L18

import Mathlib
import Definitions.hex_8e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenGraph
import Definitions.hex_f0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCoveringMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PrimLift
open GlobalTheory GlobalTheory.PrimLift GlobalTheory.PrimLift.SphericalEisensteinCover
variable {X : Type} [TopologicalSpace X] {P : Set X → (X → ℂ) → Prop}

theorem GlobalTheory.PrimLift.SphericalEisensteinCover.mem_graph_iff {O : Set X} {g : X → ℂ} (e : Etale P) :
    e ∈ (fun y => Etale.mk P y (g y)) '' O ↔ Etale.proj P e ∈ O ∧ e.val = g (Etale.proj P e) := by sorry
