-- Prove2me | Theorems.hex_27.hex_bd.Thm_GlobalTheory_NormUnitInert_Arith_descent
-- name    : GlobalTheory.NormUnitInert.Arith.descent
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:25:00.186642+00:00
-- url     : https://prove2.me/theorems/27bdcf1d-5fdb-5055-9195-3a14ea893f80
-- title:
--   Arith: descent
-- statement:
--   The Arith construction uses the descent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L90-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L90-L109

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_ee.hex_fd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_descent
import Theorems.hex_b8.hex_67.Thm_Formalism_MainNotions_J_descent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}

theorem GlobalTheory.NormUnitInert.Arith.descent (hst : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → ((p : ℕ) : 𝓞 K) ∈ P →
      P.map (RingOfIntegers.mapRingEquiv c) = P)
    {I : Ideal (𝓞 K)} (hC : Cnd c 𝔞 I) {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥)
    (hpP : ((p : ℕ) : 𝓞 K) ∈ P) (hIP : I ≤ P) :
    ∃ I', Cnd c 𝔞 I' ∧ Ideal.absNorm I' < Ideal.absNorm I := by sorry
