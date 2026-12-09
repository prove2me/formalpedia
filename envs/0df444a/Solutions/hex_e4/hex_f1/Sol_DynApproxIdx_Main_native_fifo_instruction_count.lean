-- Prove2me | solution 1 for DynApproxIdx.Main.native_fifo_instruction_count
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T20:05:01.177664+00:00
-- url     : https://prove2.me/submissions/2376340b-508b-4b9b-a647-c3bd3f8880dd

import Theorems.hex_fe.hex_11.Thm_DynApproxIdx_Main_native_fifo_regular_operation_bounds
import Theorems.hex_c4.hex_d3.Thm_DynApproxIdx_Main_native_fifo_intercoin_trace
import Theorems.hex_2f.hex_f8.Thm_DynBrooks_banked_source_data_correct
import Theorems.hex_c2.hex_e2.Thm_DynBrooks_banked_source_instruction_step
import Theorems.hex_e2.hex_bf.Thm_DynBrooks_banked_source_coroutine
import Theorems.hex_90.hex_20.Thm_DynBrooks_bank_streaming_source_job
import Theorems.hex_36.hex_0b.Thm_DynApproxIdx_Main_native_fifo_boot_instruction_charge
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO
set_option maxHeartbeats 1500000
private theorem chooseCase {P Q : Prop} (j : ℕ) (zero : j=0 → P) (regular : 0<j → Q) : P ∨ Q := by
  by_cases z:j=0
  · exact Or.inl (zero z)
  · exact Or.inr (regular (by omega))
theorem solution (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap)
    (linked : LinkedProgramSpec) (refines : LaneRefinement c e cap) (jobs : StreamingJobRunSpec)
    (clock : PhaseClockSpec) (queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec)
    (sweep : RetirementBankSpec) : InstructionCharge c e cap := by
  have source:StreamingJobStepSpec:=(bank_streaming_source_job (banked_source_coroutine (banked_source_instruction_step banked_source_data_correct).1)).1
  have init:=native_fifo_boot_instruction_charge c e cap linked native_fifo_intercoin_trace source jobs
  have remainder:=(native_fifo_regular_operation_bounds c e cap hc flush linked refines jobs queue frozen sweep).1
  intro K d R hk limit
  obtain ⟨C0,w0,c0,h0⟩:=init K d R hk limit
  obtain ⟨C1,w1,c1,h1⟩:=remainder K d R hk limit
  refine ⟨max C0 C1,max w0 w1,c0.trans (le_max_left _ _),?_⟩
  intro k hk1 σ valid w fit j hj current a b s t q r L ω v paired finish m U V Q hu hv hq liveTime bgTime last
  have w0fit: w0*widthReq k σ≤w:=(Nat.mul_le_mul_right _ (le_max_left _ _)).trans fit
  have w1fit: w1*widthReq k σ≤w:=(Nat.mul_le_mul_right _ (le_max_right _ _)).trans fit
  have p := chooseCase j (fun z=>h0 k hk1 σ valid w w0fit j hj z current ω v paired finish U V Q hu hv hq liveTime bgTime last)
    (fun z=>h1 k hk1 σ valid w w1fit j hj z current ω v paired finish U V Q hu hv hq liveTime bgTime last)
  let F:=1+(Nat.clog 2 (nAt k σ j):ℝ)+(if j=0 then (2:ℝ)^k else 1)*(U+V)+Q+((sweptSlots m q (r+1)-sweptSlots m q r:ℕ):ℝ)
  have f:0≤F:=by
    dsimp only [F]
    have u:0≤U:=by linarith
    have vv:0≤V:=by linarith
    split <;> positivity
  rcases p with ⟨st,n,start,done,early,price⟩|⟨st,n,start,done,early,price⟩
  · exact ⟨st,n,start,done,early,price.trans (mul_le_mul_of_nonneg_right (le_max_left C0 C1) f)⟩
  · exact ⟨st,n,start,done,early,price.trans (mul_le_mul_of_nonneg_right (le_max_right C0 C1) f)⟩
