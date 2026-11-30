-- Prove2me | Theorems.hex_1b.hex_d9.Thm_GlobalTheory_StabClassCount_mem_sub
-- name    : GlobalTheory.StabClassCount.mem_sub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:12.644596+00:00
-- url     : https://prove2.me/theorems/1bd999bf-d482-5837-bda6-6eaee2fe1979
-- title:
--   Stab Class Count: mem sub
-- statement:
--   The Stab Class Count construction uses the mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedCountLatticeStabilizers.lean#L17-L19

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationLatticeStatement
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountFiniteIndexSubgroupsStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedCountLatticeStabilizers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.StabClassCount
variable {ι A G : Type} [AddCommGroup A] [Group G] {V : ι → Type} [∀ i, AddCommGroup (V i)]
  (Λ : ∀ i, AddSubgroup (V i)) (φ : ∀ i, A →+ V i) (ρ : ∀ i, G →* AddMonoid.End (V i)) (m : ℕ)

theorem GlobalTheory.StabClassCount.mem_sub {g : G} {x : A} : x ∈ sub Λ φ ρ m g ↔ ∀ i, ∃ y ∈ Λ i, m • ρ i g y = φ i x := by sorry
