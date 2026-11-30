-- Prove2me | Theorems.hex_05.hex_fb.Thm_GlobalTheory_OscGauss_ParDer_der_dot
-- name    : GlobalTheory.OscGauss.ParDer.der_dot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:22:30.256879+00:00
-- url     : https://prove2.me/theorems/05fb8eba-223c-5d50-8060-361a796f30bc
-- title:
--   Par Der: der dot
-- statement:
--   The Par Der construction uses the der dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentity.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasDerivAtGaussianParametersAtIdentity.lean#L20-L24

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

theorem GlobalTheory.OscGauss.ParDer.der_dot {u v : ℝ → m → ℂ} {u' v' : m → ℂ} {s : ℝ}
    (hu : ∀ i, HasDerivAt (fun t => u t i) (u' i) s) (hv : ∀ i, HasDerivAt (fun t => v t i) (v' i) s) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v s + u s ⬝ᵥ v') s := by sorry
