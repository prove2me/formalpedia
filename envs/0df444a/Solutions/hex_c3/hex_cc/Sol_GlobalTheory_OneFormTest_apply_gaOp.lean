-- Prove2me | solution 1 for GlobalTheory.OneFormTest.apply_gaOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:28:41.167878+00:00
-- url     : https://prove2.me/submissions/b535b8cf-4185-4173-b83f-ac63c3f0f912

import Mathlib
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_90.hex_ff.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TranslateRepresentations
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DownUpLambdaOperators
import Definitions.hex_97.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalOfRowTestOfScalar
import Theorems.hex_d0.hex_ec.Thm_Formalism_L2_DIV_level_idempotent_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.BasicNotions Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.OneFormTest
namespace GlobalTheory.OneFormTest
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {S : CSD K} {σ : K →+* ℂ} {G : Type} [Group G] [Fintype G]
    (r : Representation K G S.Forms) {H E : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup E] [Module ℂ E]
    (ρ : Representation ℂ G E) (j : S.Forms →ₛₗ[σ] H) (Θ : H →ₗ[ℂ] E) (h : ∀ g x, Θ (j (r g x)) = ρ g (Θ (j x)))
    (Y : Finset (G → K)) (hY : ∀ y, ∑ g, σ ((idemOf Y).coeff g) • ρ g y = y) (x : S.Forms) :
    Θ (j (S.gaOp r (goodAt Y ⊥ 1) x)) = Θ (j x) := by
  rw [goodAt, level_idempotent_bot, mul_one, CSD.gaOp, LinearMap.sum_apply, map_sum, map_sum, ← hY (Θ (j x))]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [LinearMap.smul_apply, map_smulₛₗ, map_smul, h]
end GlobalTheory.OneFormTest
