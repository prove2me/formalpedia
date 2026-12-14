-- Prove2me | Theorems.hex_0c.hex_56.Thm_SimpleOmega94_speedup_ram_p4c
-- name    : SimpleOmega94.speedup_ram_p4c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:40:32.408096+00:00
-- url     : https://prove2.me/theorems/0c569918-781e-5b39-b837-fae25d0016d9
-- title:
--   Universal Single-Clock Simulator Phase 4c: Attachment Packet Emitter and Cell Loop-Back
-- statement:
--   This theorem constructs and verifies Phase 4c (`phase4EmitAttProg`, length $259$) of the universal single-clock RAM simulator in Section 8 (`SimpleOmega94.single_clock_speedup`). Given the fixed `emitPktProg` gadget (length $43$) from `SimpleOmega94.speedup_ram_shell`, `phase4EmitAttProg` picks up immediately after `phase4EmitPrefixProg` (`speedup_ram_p4b`) with cursor `attBase` (`SBase + 20`), internal-width base `intWBase` (`SBase + 21`), and `pkt[1] = c` (`SBase + 24`), iterates over all $n_T$ attachment records of cell `c`, and deterministically serializes the attachment packet stream $L_{\mathrm{att}}$ into `batchBuf`:
--
--   - for each **internal attachment** (`att j' 5 = 0`, internal bundle $b < n_I$ of width $\mathrm{intW}(b)$), emits a **Type-$4$ packet** `(4, c, att_0, att_1, att_2, att_3, att_4, b, intW b)`;
--   - for each **outer attachment** (`att j' 5 = 1`, outer bundle $b < \mathrm{numOuter}$ of width $a_w = \mathrm{outerW}(b)$), emits $\lceil a_w / w \rceil$ **Type-$5$ sub-word packets** `(5, c, att_0, att_1, att_2, att_3, att_4 + s · w, min(w, a_w - s · w), sliceWord (ζ b) s)` fetching each pre-guessed packed $\zeta$-word directly from `ζBuf`.
--
--   Finally, `phase4EmitAttProg` increments the cell index `c := c + 1` at `SBase + 13` and jumps back to `pc4` in at most $(150 w + 85)\,|L_{\mathrm{att}}| + 80\,n_T + 40$ deterministic steps, advancing `curPkts` by $|L_{\mathrm{att}}|$ and `bitPos` by $10 w \cdot |L_{\mathrm{att}}|$, writing exact bits `emitListMem bitPos L_att`, and preserving all memory outside `batchBuf`, `SBase + {10, 12, 13}`, and cell temporaries.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 3e: Simulator Phase 4c — attachment packet emitter for Types 4 & 5 and cell loop-back):**
Given the fixed `emitPktProg` gadget (len `43`) from `speedup_ram_shell`, constructs the fixed
`259`-instruction `phase4EmitAttProg` that reads the `nT` attachment records of cell `c`, emits
all Type-4 (internal bundle) and Type-5 (packed `ζ` outer bundle) packets into `batchBuf`,
increments the cell index `c := c + 1`, and jumps back to `pc4`. -/
theorem speedup_ram_p4c :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    let mkPkt : (w : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
      fun w a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
        match f.1 with
        | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
        | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
        | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0
    let isCellTemp : ℕ → ℕ → Prop := fun SBase a =>
      a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)
    let emitListMem : ∀ {w : ℕ}, ℕ → List (Fin 10 → BitVec w) → (ℕ → BitVec w) → (ℕ → BitVec w) :=
      fun {w} bitPos L m a =>
        if _h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
          let d := a - bitPos
          let k := d / (10 * w)
          let rem := d % (10 * w)
          if _h9 : rem < 9 * w then
            if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
            then BitVec.ofNat w 1 else 0
          else m a
        else m a
    let outerNumWords : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → Fin nO → ℕ :=
      fun w {_} outerW b => (outerW b + w - 1) / w
    let outerWordOff : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → ℕ → ℕ :=
      fun w {_} outerW k => ∑ i : Fin _, if i.1 < k then outerNumWords w outerW i else 0
    let sliceWord : ∀ {w aw : ℕ}, (Fin aw → Bool) → ℕ → BitVec w :=
      fun {w aw} v s =>
        let subLen := min w (aw - s * w)
        BitVec.ofNat w (∑ off : Fin subLen,
          if hoff : s * w + off.1 < aw then if v ⟨s * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0)
    ∃ phase4EmitAttProg : (ℕ → RAMProgram) → ℕ → ℕ → RAMProgram,
      (∀ (emitPktProg : ℕ → RAMProgram),
        (∀ pc, (emitPktProg pc).length = 43) →
        ∀ pcEAtt pc4, (phase4EmitAttProg emitPktProg pcEAtt pc4).length = 259) ∧
      (∀ {w : ℕ} (_hw : 4 ≤ w)
        {emitPktProg : ℕ → RAMProgram},
        (∀ pc, (emitPktProg pc).length = 43) →
        (∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
          progAt prog pc₀ (emitPktProg pc₀) →
          memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
            st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
            st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
            ∀ (pkt : Fin 10 → BitVec w),
              (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
              ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
                detExec prog steps st
                  { st with
                    pc := pc₀ + 43
                    regs := regs'
                    mem := fun a =>
                      if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                      else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                      else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                        let d := a - bitPos
                        if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                        then BitVec.ofNat w 1 else 0
                      else st.mem a }) →
        ∀ {prog : RAMProgram} {pcEAtt pc4 SBase memBound outerWPtr ζBufBase cp intWBase attBase
            numOuter nI nT c curPkts bitPos : ℕ}
          (outerW : Fin numOuter → ℕ)
          (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
          (intW : Fin nI → ℕ) (att : Fin nT → Fin 7 → ℕ),
          progAt prog pcEAtt (phase4EmitAttProg emitPktProg pcEAtt pc4) →
          memBound + 19 ≤ SBase →
          cp + 4 ≤ memBound → intWBase + nI ≤ memBound → attBase + 7 * nT ≤ memBound →
          outerWPtr + numOuter ≤ memBound →
          SBase + 32 + numOuter ≤ ζBufBase →
          ζBufBase + outerWordOff w outerW numOuter ≤ bitPos →
          (∀ j' : Fin nT,
            att j' 5 ≤ 1 ∧
            (att j' 5 = 0 → att j' 6 < nI) ∧
            (att j' 5 = 1 → att j' 6 < numOuter) ∧
            (∀ f : Fin 7, att j' f < 2 ^ w) ∧
            att j' 4 + (if h : att j' 5 = 1 ∧ att j' 6 < numOuter then outerW ⟨att j' 6, h.2⟩ else 0) < 2 ^ w) →
          ∀ (st : RAMState w), st.pc = pcEAtt → st.halted = false →
            st.regs 7 = BitVec.ofNat w SBase →
            st.mem SBase = BitVec.ofNat w memBound →
            st.mem (memBound + 7) = BitVec.ofNat w w →
            st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
            st.mem (SBase + 3) = BitVec.ofNat w outerWPtr →
            st.mem (SBase + 5) = BitVec.ofNat w ζBufBase →
            st.mem (SBase + 10) = BitVec.ofNat w curPkts →
            st.mem (SBase + 12) = BitVec.ofNat w bitPos →
            st.mem (SBase + 13) = BitVec.ofNat w c →
            st.mem (SBase + 14) = BitVec.ofNat w cp →
            st.mem (SBase + 20) = BitVec.ofNat w attBase →
            st.mem (SBase + 21) = BitVec.ofNat w intWBase →
            st.mem (SBase + 24) = BitVec.ofNat w c →
            st.mem (cp + 3) = BitVec.ofNat w nT →
            (∀ b : Fin nI, st.mem (intWBase + b.1) = BitVec.ofNat w (intW b)) →
            (∀ (j' : Fin nT) (f : Fin 7), st.mem (attBase + 7 * j'.1 + f.1) = BitVec.ofNat w (att j' f)) →
            (∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) →
            (∀ b : Fin numOuter,
              st.mem (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) →
            (∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
              st.mem (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) →
            let L_att : List (Fin 10 → BitVec w) := (List.ofFn fun j' : Fin nT =>
              if att j' 5 = 0 then
                let b := att j' 6
                let iw := if hb : b < nI then intW ⟨b, hb⟩ else 0
                [mkPkt w 4 c (att j' 0) (att j' 1) (att j' 2)
                  (att j' 3) (att j' 4) b (BitVec.ofNat w iw)]
              else
                let b := att j' 6
                let aw := if hb : b < numOuter then outerW ⟨b, hb⟩ else 0
                let numSub := (aw + w - 1) / w
                List.ofFn fun s : Fin numSub =>
                  let subLen := min w (aw - s.1 * w)
                  let ζWord : BitVec w := BitVec.ofNat w
                    (∑ off : Fin subLen,
                      if hb : b < numOuter then
                        if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                          if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                        else 0
                      else 0)
                  mkPkt w 5 c (att j' 0) (att j' 1) (att j' 2)
                    (att j' 3) (att j' 4 + s.1 * w) subLen ζWord).flatten
            bitPos + L_att.length * (10 * w) < 2 ^ w → curPkts + L_att.length < 2 ^ w →
            ∃ steps r' m',
              steps ≤ (150 * w + 85) * L_att.length + 80 * nT + 40 ∧
              r' 7 = BitVec.ofNat w SBase ∧
              m' (SBase + 10) = BitVec.ofNat w (curPkts + L_att.length) ∧
              m' (SBase + 12) = BitVec.ofNat w (bitPos + L_att.length * (10 * w)) ∧
              m' (SBase + 13) = BitVec.ofNat w (c + 1) ∧
              (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
                m' a = emitListMem bitPos L_att st.mem a) ∧
              detExec prog steps st { st with pc := pc4, regs := r', mem := m' }) := by
  sorry

end SimpleOmega94
