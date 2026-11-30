-- Prove2me | Theorems.hex_11.hex_b5.Thm_GlobalTheory_T_normalizing_element_fundamental_domain_scaling
-- name    : GlobalTheory.T.normalizing_element_fundamental_domain_scaling
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:46.538078+00:00
-- url     : https://prove2.me/theorems/11b5c4cb-3db3-54ca-a4c0-4328f8066994
-- title:
--   T: normalizing element fundamental domain scaling
-- statement:
--   The T construction uses the normalizing element fundamental domain scaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizingElementFundamentalDomainScalingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizingElementFundamentalDomainScalingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_ca.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScaling
import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScalingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory.SupMeas
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.normalizing_element_fundamental_domain_scaling : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (N Q : Subgroup G) (m : G), IsClosed (N : Set G) → (∀ n ∈ N, m * n * m⁻¹ ∈ N ∧ m⁻¹ * n * m ∈ N) → ∀ (νN : Measure N) (E : Set N), IsFundamentalDomain (Q.subgroupOf N) E νN → ∀ c : ENNReal, c ≠ 0 → (∀ S : Set N, c * νN (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' S))) = νN S) → IsFundamentalDomain ((Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf N) (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' E))) νN := by sorry
