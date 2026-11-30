-- Prove2me | Theorems.hex_10.hex_bb.Thm_GlobalTheory_MemberDetLaws_invProd_coe
-- name    : GlobalTheory.MemberDetLaws.invProd_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:55:49.877026+00:00
-- url     : https://prove2.me/theorems/10bb4bbf-7d27-57a2-8520-cdb387dcd36a
-- title:
--   Member Det Laws: inv Prod coe
-- statement:
--   The Member Det Laws construction uses the inv Prod coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PowEqOneOfUnitary.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PowEqOneOfUnitary.lean#L60-L66

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_92.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowEqOneOfUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.MemberDetLaws

theorem GlobalTheory.MemberDetLaws.invProd_coe {E ι : Type} [Field E] [StarRing E] [Fintype ι] (σ : ι → E →+* ℂ)
    (z : unitary E) : ((invProd σ z : ℂˣ) : ℂ) = ∏ i, (σ i (z : E))⁻¹ := by sorry
