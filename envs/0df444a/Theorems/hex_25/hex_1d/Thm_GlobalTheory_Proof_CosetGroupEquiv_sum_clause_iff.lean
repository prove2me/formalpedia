-- Prove2me | Theorems.hex_25.hex_1d.Thm_GlobalTheory_Proof_CosetGroupEquiv_sum_clause_iff
-- name    : GlobalTheory.Proof.CosetGroupEquiv.sum_clause_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:26:22.300001+00:00
-- url     : https://prove2.me/theorems/251db848-b3fe-4371-b939-22cc5af4a916
-- title:
--   Coset Group Equiv: sum clause iff
-- statement:
--   The Coset Group Equiv construction uses the sum clause iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CosetGroupEquiv.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CosetGroupEquiv.lean#L28-L47

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CosetGroupMembership
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassesDoubleCosets
import Definitions.hex_d8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CosetGroupEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.CosetGroupEquiv
open NumberField IsDedekindDomain Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
variable {G : Type} [Group G]

theorem GlobalTheory.Proof.CosetGroupEquiv.sum_clause_iff (Γ K : Subgroup G) (m : ℝ) :
    (∀ (ι : Type) [Fintype ι] (y : ι → G),
      Function.Bijective (fun i => (DoubleCoset.mk Γ K (y i) : ClassSet Γ K)) →
      ∑ i, ((Nat.card (CosetGroupMembership.cosetGrp Γ K (y i)) : ℕ) : ℝ)⁻¹ = m) ↔
    (∀ [Fintype (ClassSet Γ K)] (s : ClassSet Γ K → G), (∀ c, DoubleCoset.mk Γ K (s c) = c) →
      ∑ c, ((Nat.card (stabAt Γ K (s c)) : ℕ) : ℝ)⁻¹ = m) := by sorry
