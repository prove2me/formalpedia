-- Prove2me | solution 1 for BookProof.YangMillsAbelianNoGap.realCoeff_prod
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T12:06:14.825401+00:00
-- url     : https://prove2.me/submissions/815821ab-566e-4bca-9b26-9bc2aa7e2afc

-- Generated from ChapterYangMillsAbelianNoGap.lean — solution of BookProof.YangMillsAbelianNoGap.realCoeff_prod
import Mathlib
import Definitions.hex_b5.hex_02.Def_ChapterYangMillsAbelianNoGap
import Theorems.hex_ab.hex_7f.Thm_BookProof_YangMillsAbelianNoGap_realCoeff_one
import Theorems.hex_fc.hex_74.Thm_BookProof_YangMillsHermite_RealCoeff_mul
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_b7.hex_ab.Def_ChapterGaussCoordCombo
import Definitions.hex_08.hex_84.Def_ChapterSqueezedGaussStates
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_9d.hex_97.Def_ChapterSirkFinitePrecision
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
open BookProof.YangMillsAbelianNoGap




open MvPolynomial MeasureTheory
open BookProof.HermiteProductCore BookProof.GaussCoordCombo BookProof.SqueezedGaussStates
open BookProof.YangMillsHermite BookProof.FarisLavine BookProof.HermiteGalerkin

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {S : Finset (Fin d)} {f : Fin d → MvPolynomial (Fin d) ℂ}
    (h : ∀ j ∈ S, RealCoeff (f j)) : RealCoeff (∏ j ∈ S, f j) := by

  classical
  induction S using Finset.induction_on with
  | empty => simpa using realCoeff_one
  | insert a S ha ih =>
      rw [Finset.prod_insert ha]
      exact RealCoeff.mul (h a (Finset.mem_insert_self a S))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
