-- Prove2me | Theorems.hex_20.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_adjoin_int_7e10e0821ae9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_adjoin_int_7e10e0821ae9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:24:33.661809+00:00
-- url     : https://prove2.me/theorems/20a3ae7b-aba0-56e3-99f0-da014f1c38bc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof exists nat mul mem adjoin int 7e10e0821ae9: P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof exists nat mul mem adjoin int 7e10e0821ae9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nm Sections Rational Proof exists nat mul mem adjoin int 7e10e0821ae9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L61-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNmSectionsRational.lean#L61-L88

import Mathlib
import Definitions.hex_66.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNmSectionsRational
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel.NmSectionsRationalProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_adjoin_int_7e10e0821ae9 [CharZero Ω] {S : Set Ω} {x : Ω} (hx : x ∈ Algebra.adjoin ℚ S) :
    ∃ n : ℕ, 1 ≤ n ∧ (n : Ω) * x ∈ Algebra.adjoin ℤ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NmSectionsRationalProof».«exists_nat_mul_mem_adjoin_int» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NmSectionsRationalProof_exists_nat_mul_mem_adjoin_int_7e10e0821ae9
