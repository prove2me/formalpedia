-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.allHorizonDisplacementBound_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:35:18.136504+00:00
-- url     : https://prove2.me/submissions/d5e79954-1240-4c61-8811-8980c45484eb

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_7f.hex_48.Thm_V7_Stage6StrictDeterministic_hardMinimizer_apply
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
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution
    {Ω : Type*} [MeasurableSpace Ω]
    (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint) (eps : ℝ)
    (N : ℕ) (ω : Ω) {H : ℝ} (hH : 0 < H) :
    allHorizonDisplacementBound method x0 eps N ω < H ↔
      (∀ obs ∈ causalTrace method x0 (strictAffineOracle eps x0) N ω,
        obs.point 0 - x0 0 < H) ∧
      ∀ m ≤ N,
        (method ω).output m
          (causalTrace method x0 (strictAffineOracle eps x0) m ω) 0 - x0 0 < H := by
  induction N with
  | zero =>
      simp [allHorizonDisplacementBound, hH]
  | succ n ih =>
      constructor
      · intro hb
        rw [allHorizonDisplacementBound, max_lt_iff, max_lt_iff] at hb
        rcases hb with ⟨hprev, hquery, hout⟩
        have hprev' := (ih).mp hprev
        constructor
        · intro obs hobs
          rw [causalTrace_succ] at hobs
          simp only [List.mem_append, List.mem_singleton] at hobs
          rcases hobs with hobs | rfl
          · exact hprev'.1 obs hobs
          · simpa [O3.PairOracle.observe] using hquery
        · intro m hm
          by_cases hmn : m ≤ n
          · exact hprev'.2 m hmn
          · have hmEq : m = n + 1 := by omega
            subst m
            exact hout
      · rintro ⟨htrace, houtput⟩
        rw [allHorizonDisplacementBound, max_lt_iff, max_lt_iff]
        refine ⟨(ih).mpr ⟨?_, fun m hm => houtput m (hm.trans (Nat.le_succ n))⟩, ?_,
          houtput (n + 1) le_rfl⟩
        · intro obs hobs
          exact htrace obs (by simp [causalTrace_succ, hobs])
        · have hlast := htrace
            ((strictAffineOracle eps x0).observe
              (causalQuery method x0 ω n
                (causalTrace method x0 (strictAffineOracle eps x0) n ω)))
            (by simp [causalTrace_succ])
          simpa [O3.PairOracle.observe] using hlast
end V7.Stage7StrictRandomizedExpected
