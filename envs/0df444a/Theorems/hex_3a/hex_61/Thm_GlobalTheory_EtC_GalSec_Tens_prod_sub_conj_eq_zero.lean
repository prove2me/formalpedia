-- Prove2me | Theorems.hex_3a.hex_61.Thm_GlobalTheory_EtC_GalSec_Tens_prod_sub_conj_eq_zero
-- name    : GlobalTheory.EtC.GalSec.Tens.prod_sub_conj_eq_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:37:03.545303+00:00
-- url     : https://prove2.me/theorems/3a617800-62a0-5c78-a17a-3f1f0c13468c
-- title:
--   Tens: prod sub conj eq zero
-- statement:
--   The Tens construction uses the prod sub conj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdSubConjEqZero.lean#L87-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProdSubConjEqZero.lean#L87-L93

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantApply
import Definitions.hex_69.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDvd
import Definitions.hex_f4.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdSubConjEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GalSec GlobalTheory.EtC.GalSec.Tens
open Polynomial
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem GlobalTheory.EtC.GalSec.Tens.prod_sub_conj_eq_zero [Algebra.IsAlgebraic K Ω] [Normal K Ω] [Algebra.IsSeparable K Ω]
    {B : Type} [CommRing B] (g₀ σ' : Ω →+* B)
    (h : σ'.comp (algebraMap K Ω) = g₀.comp (algebraMap K Ω)) (θ : Ω) :
    ∏ s ∈ conj K Ω θ, (σ' θ - g₀ s) = 0 := by sorry
