-- Prove2me | solution 1 for GlobalTheory.T.exponentialPolynomial_eq_zero_of_eqOn_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:33:39.168516+00:00
-- url     : https://prove2.me/submissions/97ab373c-d57d-43a8-922b-fd1674f11473

import Mathlib
import Definitions.hex_d4.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIoo
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemExpSolCons
import Definitions.hex_7d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialPolynomialEqZeroOfEqOnIooStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_8c.hex_50.Thm_GlobalTheory_HCF_expSol_eq_zero_of_eqOn_Ioo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : List ℂ) (f : ℝ → ℂ), f ∈ expSol l → ∀ s t : ℝ, s < t → (∀ x ∈ Set.Ioo s t, f x = 0) → f = 0 := by
  first | exact @GlobalTheory.HCF.expSol_eq_zero_of_eqOn_Ioo | exact GlobalTheory.HCF.expSol_eq_zero_of_eqOn_Ioo | (intros; apply GlobalTheory.HCF.expSol_eq_zero_of_eqOn_Ioo <;> assumption)
end _root_.GlobalTheory.T
