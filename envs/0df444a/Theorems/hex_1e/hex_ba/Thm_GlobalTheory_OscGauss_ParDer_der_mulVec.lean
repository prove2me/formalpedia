-- Prove2me | Theorems.hex_1e.hex_ba.Thm_GlobalTheory_OscGauss_ParDer_der_mulVec
-- name    : GlobalTheory.OscGauss.ParDer.der_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:07:46.004126+00:00
-- url     : https://prove2.me/theorems/1eba524a-5cc7-5629-84df-b706cd181749
-- title:
--   Par Der: der mul Vec
-- statement:
--   The Par Der construction uses the der mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentity.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentity.lean#L26-L29

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_87.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegBaseY
import Definitions.hex_96.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtInvDetAndInvAtIdentityStatement
import Definitions.hex_ff.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasDerivAtGaussianParametersAtIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.Mem.Osc GlobalTheory.OscGauss Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.OscGauss GlobalTheory.OscGauss.ParDer
variable {l m n : Type} [Fintype m]

theorem GlobalTheory.OscGauss.ParDer.der_mulVec {M : ℝ → Matrix l m ℂ} {v : ℝ → m → ℂ} {M' : Matrix l m ℂ} {v' : m → ℂ} {s : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) s) (hv : ∀ i, HasDerivAt (fun t => v t i) (v' i) s)
    (i : l) : HasDerivAt (fun t => (M t *ᵥ v t) i) ((M' *ᵥ v s + M s *ᵥ v') i) s := by sorry
