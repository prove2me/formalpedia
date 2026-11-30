-- Prove2me | Theorems.hex_1c.hex_20.Thm_V7_Stage8Main_aboveTrialFor_spec
-- name    : V7.Stage8Main.aboveTrialFor_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:22:46.321773+00:00
-- url     : https://prove2.me/theorems/1c20b6d1-4c72-599d-9fdc-aa549043af6c
-- title:
--   Stage8 Main: above Trial For spec
-- statement:
--   The Stage8 Main construction uses the above Trial For spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean#L137-L151
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage8Main/LocalDispatch.lean#L137-L151

import Definitions.hex_43.hex_d5.Def_V7_Proofs_Stage1E03_Proof
import Definitions.hex_b8.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Proof
import Definitions.hex_ac.hex_c5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Proof
import Definitions.hex_ab.hex_5b.Def_V7_Proofs_Stage2Resume_Closure
import Definitions.hex_78.hex_36.Def_V7_Proofs_Stage8Main_LocalDispatch
set_option autoImplicit true
open V7 V7.Stage8Main

theorem V7.Stage8Main.aboveTrialFor_spec (p : ℝ) (hp : 2 < p)
    (eps M D : ℝ) (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (x0 : Point d) (cached : CachedPair d) :
    ∀ inst : PositiveInstance p d x0,
      cached.observation = inst.oracle.observe x0 →
      eps < lpNorm (conjugateExponent p) (inst.oracle.gradient x0) →
      D ≥ lpNorm (conjugateExponent p) (inst.oracle.gradient x0) / M →
      ∃ (report : TrialReport d) (w : AboveTrialWitness p d),
        (aboveTrialFor p hp eps M D heps hM hD x0 cached).Executes
          M D cached inst.oracle report ∧
        TrialCertificate eps p M D inst.L inst.R cached inst.oracle report ∧
        AboveTrialOperationalContract p eps M D x0 cached inst.oracle report w ∧
        (report.calls : ℝ) ≤
          aboveConstant p hp * (M * D / eps) ^ (p / (p + 2)) := by sorry
