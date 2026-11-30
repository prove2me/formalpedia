-- Prove2me | Theorems.hex_09.hex_c2.Thm_GlobalTheory_SupMeas_isFundamentalDomain_conj_inv
-- name    : GlobalTheory.SupMeas.isFundamentalDomain_conj_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:22:26.459326+00:00
-- url     : https://prove2.me/theorems/09c20e23-273f-5059-ac78-094dfdef5365
-- title:
--   Sup Meas: is Fundamental Domain conj inv
-- statement:
--   The Sup Meas construction uses the is Fundamental Domain conj inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizingElementFundamentalDomainScaling.lean#L9-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalizingElementFundamentalDomainScaling.lean#L9-L66

import Mathlib
import Definitions.hex_26.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupMeas
import Definitions.hex_ca.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizingElementFundamentalDomainScaling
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
open GlobalTheory GlobalTheory.SupMeas

theorem GlobalTheory.SupMeas.isFundamentalDomain_conj_inv {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (N Q : Subgroup G) (m : G) (_hN : IsClosed (N : Set G))
    (hm : ∀ n ∈ N, m * n * m⁻¹ ∈ N ∧ m⁻¹ * n * m ∈ N) (νN : Measure N) (E : Set N)
    (hE : IsFundamentalDomain (Q.subgroupOf N) E νN) (c : ENNReal) (hc : c ≠ 0)
    (hmod : ∀ S : Set N,
      c * νN (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' S))) = νN S) :
    IsFundamentalDomain ((Q.map (MulAut.conj m⁻¹).toMonoidHom).subgroupOf N)
      (Subtype.val ⁻¹' ((fun g => m⁻¹ * g * m) '' (Subtype.val '' E))) νN := by sorry
