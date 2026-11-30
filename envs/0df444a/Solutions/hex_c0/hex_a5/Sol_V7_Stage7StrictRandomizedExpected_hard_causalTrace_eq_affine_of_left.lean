-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.hard_causalTrace_eq_affine_of_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:35:15.600228+00:00
-- url     : https://prove2.me/submissions/2e4870bb-cb2d-4e5a-b9ad-aa23825e75d2

import Definitions.hex_ae.hex_9d.Def_V7_Proofs_Stage7StrictRandomizedExpected_Displacement
import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
import Theorems.hex_b5.hex_da.Thm_V7_Stage6StrictDeterministic_hard_affine_observation_eq
import Theorems.hex_e8.hex_13.Thm_V7_Stage6StrictDeterministic_scalarPairingCLM_apply
import Theorems.hex_c3.hex_b2.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_cons
import Theorems.hex_60.hex_1b.Thm_V7_Stage6StrictDeterministic_traceDisplacementBound_nil
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage6StrictDeterministic.hardMinimizer_apply
attribute [local simp] V7.Stage6StrictDeterministic.scalarPairingCLM_apply
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_cons
attribute [local simp] V7.Stage6StrictDeterministic.traceDisplacementBound_nil



set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (eps H : ℝ)
    (x0 : StrictPoint) (ω : Ω) (N : ℕ)
    (hleft : ∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
      obs.point 0 - x0 0 < H) :
    causalTrace method x0 (hardOracle eps x0 H) N ω =
      causalTrace method x0 (strictAffineOracle eps x0) N ω := by
  induction N with
  | zero => rfl
  | succ N ih =>
      have hleftN : ∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
          obs.point 0 - x0 0 < H := by
        intro obs hobs
        exact hleft obs (by simp [causalTrace_succ, hobs])
      rw [causalTrace_succ, causalTrace_succ, ih hleftN]
      congr 1
      congr 1
      apply hard_affine_observation_eq
      have hq := hleft
        ((strictAffineOracle eps x0).observe
          (causalQuery method x0 ω N
            (causalTrace method x0 (strictAffineOracle eps x0) N ω)))
        (by simp [causalTrace_succ])
      simpa [O3.PairOracle.observe] using hq
end V7.Stage7StrictRandomizedExpected
