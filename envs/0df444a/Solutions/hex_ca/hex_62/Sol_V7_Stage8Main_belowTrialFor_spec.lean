-- Prove2me | solution 1 for V7.Stage8Main.belowTrialFor_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:23:04.577961+00:00
-- url     : https://prove2.me/submissions/25168dce-bdf5-4a58-8fc2-0305b56d2952

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch
import Theorems.hex_8e.hex_87.Thm_V7_belowTrial


set_option autoImplicit true
open V7 V7.Stage8Main
namespace V7.Stage8Main
theorem _root_.solution (p : ℝ) (hp : 1 < p) (hp2 : p < 2)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    ∀ inst : PositiveInstance p d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm (conjugateExponent p) (inst.oracle.gradient x0) →
      D ≥ lpNorm (conjugateExponent p) (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d) (w : BelowTrialWitness p d),
        (belowTrialFor p hp hp2 eps M D heps hM hD x0 cached).Executes
          M D cached inst.oracle report ∧
        TrialCertificate eps p M D inst.L inst.R cached inst.oracle report ∧
        BelowTrialOperationalContract p eps M D x0 cached inst.oracle report w ∧
        (report.calls : ℝ) ≤
          4 * Real.sqrt (M * D / ((p - 1) * eps)) + 2 ∧
        (report.calls : ℝ) ≤
          (4 / Real.sqrt (p - 1) + 2) * Real.sqrt (M * D / eps) :=
  Classical.choose_spec (V7.belowTrial p hp hp2 d eps M D heps hM hD x0 cached)
end V7.Stage8Main
