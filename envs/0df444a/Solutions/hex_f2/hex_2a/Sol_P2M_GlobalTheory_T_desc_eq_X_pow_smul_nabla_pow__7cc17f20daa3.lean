-- Prove2me | solution 1 for P2M_GlobalTheory_T_desc_eq_X_pow_smul_nabla_pow__7cc17f20daa3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:18:22.206059+00:00
-- url     : https://prove2.me/submissions/ac89a2a4-6fec-40a6-be5f-047ad85eef96

import Mathlib
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescEqXPowSmulNablaPow
import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescEqXPowSmulNablaPowStatement
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_DescFalling_desc_eq_X_pow_smul_nabla_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι} (C : Conn P) (k : ℕ) (v : Vec K a ι), C.desc k v = (X : K⟦X⟧) ^ k • (C.nabla ^ k) v := by
  first | exact @GlobalTheory.DescFalling.desc_eq_X_pow_smul_nabla_pow | exact GlobalTheory.DescFalling.desc_eq_X_pow_smul_nabla_pow | (intros; apply GlobalTheory.DescFalling.desc_eq_X_pow_smul_nabla_pow <;> assumption)
end _root_.GlobalTheory.T
