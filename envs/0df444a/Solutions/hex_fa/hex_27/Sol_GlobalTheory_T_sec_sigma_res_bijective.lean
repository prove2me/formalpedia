-- Prove2me | solution 1 for GlobalTheory.T.sec_sigma_res_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:31:20.641803+00:00
-- url     : https://prove2.me/submissions/b5d16060-7935-438d-b058-674642142ff6

import Mathlib
import Definitions.hex_6f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecSigmaBijective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecSigmaBijectiveStatement
import Theorems.hex_2b.hex_b5.Thm_GlobalTheory_EtC_sec_sigma_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) {ι : Type} (V : ι → Scheme.{0}), Function.Bijective fun (a : Sec F (∐ V)) (i : ι) => Sec.res (Sigma.ι V i) a := by
  first | (exact @GlobalTheory.EtC.sec_sigma_bijective) | (exact GlobalTheory.EtC.sec_sigma_bijective) | (intros; apply GlobalTheory.EtC.sec_sigma_bijective  <;> assumption)
end _root_.GlobalTheory.T
