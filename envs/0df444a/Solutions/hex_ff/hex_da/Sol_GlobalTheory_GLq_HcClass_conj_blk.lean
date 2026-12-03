-- Prove2me | solution 1 for GlobalTheory.GLq.HcClass.conj_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:08.664554+00:00
-- url     : https://prove2.me/submissions/d7001493-3027-47e0-a712-04dc57b0a1ea

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
import Theorems.hex_54.hex_bf.Thm_GlobalTheory_GLm_ParBasic_blkM_eq
import Theorems.hex_12.hex_e6.Thm_GlobalTheory_GLm_ParBasic_blkM_mul
import Theorems.hex_cb.hex_ef.Thm_GlobalTheory_GLm_ParBasic_br_blkM
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_GLm_ParBasic_inPar_blkM
import Theorems.hex_e3.hex_50.Thm_GlobalTheory_GLm_ParBasic_tl_blkM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial GlobalTheory.GLm.ParBasic
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.HcClass
variable {g : ℕ} [Fact g.Prime]
variable {a b : ℕ}
namespace GlobalTheory.GLq.HcClass
theorem _root_.solution (P P' : Mt g a) (Q Q' : Mt g b) (M : Mt g (a + b)) (hM : InPar a M) :
    InPar a (blkM P 0 Q * M * blkM P' 0 Q') ∧ tl a (blkM P 0 Q * M * blkM P' 0 Q') = P * tl a M * P' ∧
      br a b (blkM P 0 Q * M * blkM P' 0 Q') = Q * br a b M * Q' := by
  rw [← blkM_eq hM, blkM_mul, blkM_mul, tl_blkM, br_blkM, tl_blkM, br_blkM]
  exact ⟨inPar_blkM _ _ _, rfl, rfl⟩
end GlobalTheory.GLq.HcClass
