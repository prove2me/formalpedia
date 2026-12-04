-- Prove2me | solution 1 for GlobalTheory.T.esymm_mul_schurPolynomialJacobiTrudi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:58.978256+00:00
-- url     : https://prove2.me/submissions/3641ca4c-05ca-40a0-abc2-e43e025e5be2

import Mathlib
import Definitions.hex_b9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudi
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_60.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMulSchurPolynomialJacobiTrudiStatement
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_96.hex_58.Thm_GlobalTheory_JSW_esymm_mul_schur
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (l : Fin n → ℕ), Antitone l → ∀ j ≤ n, MvPolynomial.esymm (Fin n) ℤ j * GlobalTheory.JSW.schur n l = ∑ J ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun J => J.card = j ∧ Antitone (l + (fun i => if i ∈ J then 1 else 0))), GlobalTheory.JSW.schur n (l + (fun i => if i ∈ J then 1 else 0)) := by
  first | exact @GlobalTheory.JSW.esymm_mul_schur | exact GlobalTheory.JSW.esymm_mul_schur | (intros; apply GlobalTheory.JSW.esymm_mul_schur <;> assumption)
end _root_.GlobalTheory.T
