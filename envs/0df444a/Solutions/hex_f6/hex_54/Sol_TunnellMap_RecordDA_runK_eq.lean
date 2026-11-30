-- Prove2me | solution 1 for TunnellMap.RecordDA.runK_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:24:23.037918+00:00
-- url     : https://prove2.me/submissions/cc16a66a-24b0-435e-b6f7-800f0e869efd

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
import Theorems.hex_6d.hex_37.Thm_TunnellMap_RecordDA_genStarted_step
import Theorems.hex_34.hex_c5.Thm_TunnellMap_RecordDA_stepK_eq

set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}
namespace TunnellMap.RecordDA
theorem _root_.solution (hn : 0 ≤ n) (frames : FrameFamily n) :
    ∀ (fuel : ℕ) (E : DARun n), GenStarted E →
      (stepK frames (runK frames fuel E)).isNone = true →
      runK frames fuel E = run frames E := by
  intro fuel
  induction fuel with
  | zero =>
      intro E hgen hstop
      rw [runK] at hstop ⊢
      have hs : step frames E = none := by
        rw [← stepK_eq hn frames hgen]
        exact Option.isNone_iff_eq_none.mp hstop
      rw [run, hs]
  | succ fuel ih =>
      intro E hgen hstop
      have hkeq : stepK frames E = step frames E := stepK_eq hn frames hgen
      cases hs : stepK frames E with
      | none =>
          have hs' : step frames E = none := by rw [← hkeq]; exact hs
          have hfix : runK frames (fuel + 1) E = E := by rw [runK, hs]
          rw [hfix, run, hs']
      | some E' =>
          have hs' : step frames E = some E' := by rw [← hkeq]; exact hs
          have hfix : runK frames (fuel + 1) E = runK frames fuel E' := by
            rw [runK, hs]
          rw [hfix] at hstop ⊢
          rw [run, hs']
          exact ih E' (genStarted_step hgen hs') hstop
end TunnellMap.RecordDA
