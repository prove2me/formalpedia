-- Prove2me | solution 1 for AesGcmKdw.tail_run_nl
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:58:09.680505+00:00
-- url     : https://prove2.me/submissions/8161679a-0c09-4b72-8511-76bfad0d13ad

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_e6.hex_a4.Thm_AesGcmKdw_casc1_step
import Theorems.hex_3d.hex_de.Thm_AesGcmKdw_casc2_step
import Theorems.hex_8c.hex_d1.Thm_AesGcmKdw_casc3_step
import Theorems.hex_76.hex_20.Thm_AesGcmKdw_casc4_step
import Theorems.hex_5f.hex_56.Thm_AesGcmKdw_casc5_step
import Theorems.hex_a4.hex_3f.Thm_AesGcmKdw_casc6_step
import Theorems.hex_9a.hex_43.Thm_AesGcmKdw_casc7_step
import Theorems.hex_08.hex_f6.Thm_AesGcmKdw_fin_step
import Theorems.hex_b3.hex_ce.Thm_AesGcmKdw_stage1_step
import Theorems.hex_c1.hex_ef.Thm_AesGcmKdw_stage2_step
import Theorems.hex_b9.hex_c2.Thm_AesGcmKdw_stage3_step
import Theorems.hex_52.hex_f4.Thm_AesGcmKdw_stage4_step
import Theorems.hex_fd.hex_05.Thm_AesGcmKdw_stage5_step
import Theorems.hex_fd.hex_b8.Thm_AesGcmKdw_stage6_step
import Theorems.hex_06.hex_85.Thm_AesGcmKdw_stage7_step
import Theorems.hex_5d.hex_bb.Thm_AesGcmKdw_tstart_step

section
-- module Solutions.AesGcmDebianKdec.Fw.Exec
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

theorem Reach.trans {p : Program} {s : State} {M Q : State → Prop} (h : Reach p s M)
    (hq : ∀ s, M s → Reach p s Q) : Reach p s Q := by
  obtain ⟨sf, hst, h⟩ := h; exact Reach.steps hst (hq _ h)

/-! ## Loops -/

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.TRun
/-! # The tail of the dec-128 kernel, `+0xbe0 … +0xf28`

`TStart`, then the cascade `Casc1 … Casc(8-r)` (`r = N - k` blocks left), the stages
`Stage(9-r) … Stage7` and `Fin`.

**Interface issue.** The stub `tail_run` is not provable as stated: `Fin` loads the last output
block (`ld1 {v26.16b}, [x2]` at `+0xe94`, the bytes that `bif` would keep for a partial block)
before storing it, and `Layout` gives only `outR` (permission `r`) and `outW` for the output, not
that its bytes are not lazy-free (`canRead` needs both). With separate buffers and the last
output block lazy-free in `m0`, every hypothesis holds and the load faults. `tail_run_nl` proves
the statement with the extra hypothesis `hNL` (e.g. a `Layout` field
`outNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false`). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- **Tail** `+0xbe0 … +0xf28`, `1 ≤ N - k ≤ 8`, the output not lazy-free. -/
theorem tail_run_nl_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (M : MEnv g m0 ivP) (E : REnv g ivP R) {s : State} {k : Nat}
    (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8)
    (hNL : ∀ j, j < 16 * g.N → m0.isLazyFree (g.out + BitVec.ofNat 64 j) = false) :
    Reach (P pl ex) s (AtEnd pl ex g m0 ivP R) := by
  have h3 := E.r3
  have r8 : ∀ {b t}, SIn pl ex g m0 k 8 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => fin_step hP L M E hNL It
  have r7 : ∀ {b t}, SIn pl ex g m0 k 7 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage7_step hP L h3 It) fun _ It' => r8 It'
  have r6 : ∀ {b t}, SIn pl ex g m0 k 6 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage6_step hP L h3 It) fun _ It' => r7 It'
  have r5 : ∀ {b t}, SIn pl ex g m0 k 5 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage5_step hP L h3 It) fun _ It' => r6 It'
  have r4 : ∀ {b t}, SIn pl ex g m0 k 4 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage4_step hP L h3 It) fun _ It' => r5 It'
  have r3 : ∀ {b t}, SIn pl ex g m0 k 3 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage3_step hP L h3 It) fun _ It' => r4 It'
  have r2 : ∀ {b t}, SIn pl ex g m0 k 2 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage2_step hP L h3 It) fun _ It' => r3 It'
  have r1 : ∀ {b t}, SIn pl ex g m0 k 1 b t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (stage1_step hP L h3 It) fun _ It' => r2 It'
  have c7 : ∀ {t}, CIn pl ex g m0 k 7 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc7_step hP L h3 It) fun _ It' => r8 It'
  have c6 : ∀ {t}, CIn pl ex g m0 k 6 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc6_step hP L h3 It) fun _ h => h.elim r7 c7
  have c5 : ∀ {t}, CIn pl ex g m0 k 5 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc5_step hP L h3 It) fun _ h => h.elim r6 c6
  have c4 : ∀ {t}, CIn pl ex g m0 k 4 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc4_step hP L h3 It) fun _ h => h.elim r5 c5
  have c3 : ∀ {t}, CIn pl ex g m0 k 3 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc3_step hP L h3 It) fun _ h => h.elim r4 c4
  have c2 : ∀ {t}, CIn pl ex g m0 k 2 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc2_step hP L h3 It) fun _ h => h.elim r3 c3
  have c1 : ∀ {t}, CIn pl ex g m0 k 1 t → Reach (P pl ex) t (AtEnd pl ex g m0 ivP R) :=
    fun It => Reach.trans (casc1_step hP L h3 It) fun _ h => h.elim r2 c2
  exact Reach.trans (tstart_step hP L E I hk1 hk2) fun _ h => h.elim r1 c1

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.tail_run_nl_oai := @AesGcmKdw.tail_run_nl_oai
