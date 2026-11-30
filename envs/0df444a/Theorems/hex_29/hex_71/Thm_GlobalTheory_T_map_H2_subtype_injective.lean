-- Prove2me | Theorems.hex_29.hex_71.Thm_GlobalTheory_T_map_H2_subtype_injective
-- name    : GlobalTheory.T.map_H2_subtype_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:26.205096+00:00
-- url     : https://prove2.me/theorems/2971a3ac-33a2-49f5-8ef6-00642a4cc53e
-- title:
--   T: map H2 subtype injective
-- statement:
--   The T construction uses the map H2 subtype injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapH2SubtypeInjectiveStatement.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapH2SubtypeInjectiveStatement.lean#L8-L14

import Mathlib
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapH2SubtypeInjective
import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_9a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapH2SubtypeInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
open Formalism.NG (KO)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.map_H2_subtype_injective : ∀ {O : Type} [CommRing O] [TopologicalSpace O] {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {ε : G →* Oˣ} (Θ : NatInv ε (fun M _ _ _ => IsFGTop O M))
    {M : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [ContinuousSMul O M] (N : ℕ → Submodule O M), Monotone N → (∀ n, IsOpen (N n : Set M)) → (∀ x, ∃ n, x ∈ N n) →
    ∀ (hfg : ∀ n, IsFGTop O (N n)) (n : ℕ),
      Function.Injective (mapH2 (twist ε (N n)) (twist ε M) (N n).subtype continuous_subtype_val (twist_map ε (N n).subtype)) := by sorry
