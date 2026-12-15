-- Prove2me | Theorems.hex_25.hex_c0.Thm_SimpleOmega94_compression_step2_slot_assemble
-- name    : SimpleOmega94.compression_step2_slot_assemble
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:11:45.494774+00:00
-- url     : https://prove2.me/theorems/25c0636a-d9e5-5cf1-a7e0-4ff2972b94e4
-- title:
--   Step-2 Per-Slot Canonical Port-Record Assembly
-- statement:
--   We establish the existence, uniqueness, and trivalent tensor-network volume bound for per-slot canonical port-record assembly in Step 2 of the network compression compiler (Proposition 7.6):
--
--   There exists a universal constant $C_{\mathrm{asm}} \ge 1$ such that for every field $K$ and every slot capacity and bit-width configuration $(T_{\mathrm{cells}}, W_{\mathrm{hdr}}, R_{\mathrm{out}}, R_{\mathrm{in}}, \mathrm{cap}, B_v, B_p, B_{\mathrm{pos}})$ with $T_{\mathrm{cells}} \le 2^{B_v}$, $W_{\mathrm{hdr}} \le 2^{B_p}$, and $\mathrm{cap} < 2^{B_{\mathrm{pos}}}$:
--
--   1. **Unique canonical sorted port record array:** Given cell activation flags $\mathrm{actC}$, header bits $\mathrm{hdrBit}$, per-cell external bit lengths $\mathrm{extLen}$ and payload stream $\mathrm{valExt}$, and outgoing/incoming wire run descriptors $(\mathrm{outLen}, \mathrm{outCell}, \mathrm{outBase}, \mathrm{valOut})$ and $(\mathrm{inLen}, \mathrm{inCell}, \mathrm{inBase}, \mathrm{valIn})$ whose total active record count satisfies $\mathrm{totHdr} + \mathrm{totExt} + \mathrm{totOut} + \mathrm{totInW} \le \mathrm{cap}$ and whose composite `(cell, port)` keys $\mathrm{srcKey}(s) = \mathrm{cell}(s) + 2^{B_v} \cdot \mathrm{port}(s)$ are pairwise distinct on active items and bounded below $2^{B_v + B_p}$, there exists a unique output array $(\mathrm{actRec}, \mathrm{keyRec}, \mathrm{bitRec})$ of length $\mathrm{cap}$ whose active entries form a contiguous prefix strictly increasing in $\mathrm{keyRec}$, whose inactive entries are zeroed, and whose active `(keyRec, bitRec)` pairs coincide bijectively with the active source pairs `(srcKey, srcBit)`.
--
--   2. **Trivalent tensor-network volume bound:** Letting $\mathrm{slotPortAssembleFun} : \{0, 1\}^{\mathrm{totW}} \to K$ denote the $\{0, 1\}$-valued indicator function checking active-mask prefix validity, key-width bounds, active-key injectivity, and exact equality between the assembled sorted record array and the four source streams, and setting $k_{\mathrm{asm}} = \max\!\bigl(1, \lceil \log_2(T_{\mathrm{cells}} W_{\mathrm{hdr}} + T_{\mathrm{cells}} + R_{\mathrm{out}} + R_{\mathrm{in}} + 4\,\mathrm{cap}) \rceil\bigr)$, its trivalent network volume satisfies
--      $$\mathrm{netVol}_K(\mathrm{slotPortAssembleFun}) \le C_{\mathrm{asm}} \cdot 2^{k_{\mathrm{asm}}} (k_{\mathrm{asm}} + 1)^2 (B_v + B_p + B_{\mathrm{pos}} + k_{\mathrm{asm}} + 2).$$
--
--   This theorem isolates the per-slot header, external-bit, and wire-stream assembly step used as the first half of the final-stage compiler in Proposition 7.6.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step-2 Per-Slot Port Assembly (`compression_step2_slot_assemble`):**
Part 1 of the final-stage compiler: per-slot canonical header/external/wire-port stream expansion,
port-index addition, strict key-sorted record matching, and uniqueness/volume bound. -/
theorem compression_step2_slot_assemble :
    ∃ C_asm : ℕ, 1 ≤ C_asm ∧
      -- =======================================================================
      -- PART 1: Single-slot port-record assembly (`slotPortAssembleFun`)
      -- =======================================================================
      ((∀ (T_cells W_hdr R_out R_in cap B_v B_p : ℕ),
          T_cells ≤ 2 ^ B_v → W_hdr ≤ 2 ^ B_p →
          ∀ (actC : Fin T_cells → Bool)
            (hdrBit : Fin T_cells → Fin W_hdr → Bool)
            (extLen : Fin T_cells → ℕ) (valExt : Fin cap → Bool)
            (outLen outCell outBase : Fin R_out → ℕ) (valOut : Fin cap → Bool)
            (inLen inCell inBase : Fin R_in → ℕ) (valIn : Fin cap → Bool),
            let prefExt (c : Fin T_cells) : ℕ :=
              ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
            let totExt : ℕ := ∑ c : Fin T_cells, extLen c
            let prefOut (r : Fin R_out) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
            let totOut : ℕ := ∑ r : Fin R_out, outLen r
            let prefIn (r : Fin R_in) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
            let totInW : ℕ := ∑ r : Fin R_in, inLen r
            let totHdr : ℕ := (Finset.univ.filter fun c : Fin T_cells => actC c = true).card * W_hdr
            totExt ≤ cap → totOut ≤ cap → totInW ≤ cap →
            totHdr + totExt + totOut + totInW ≤ cap →
            (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) →
            (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outCell r < 2 ^ B_v ∧ outBase r + q < 2 ^ B_p) →
            (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inCell r < 2 ^ B_v ∧ inBase r + q < 2 ^ B_p) →
            let srcKey :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
              match s with
              | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
              | Sum.inr (Sum.inl pos) =>
                  if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
                    let c := Classical.choose h
                    c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
                  else 0
              | Sum.inr (Sum.inr (Sum.inl pos)) =>
                  if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
                    let r := Classical.choose h
                    outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
                  else 0
              | Sum.inr (Sum.inr (Sum.inr pos)) =>
                  if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
                    let r := Classical.choose h
                    inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
                  else 0
            let srcAct :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, _) => actC c
              | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
              | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
              | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
            let srcBit :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, j) => hdrBit c j
              | Sum.inr (Sum.inl pos) => valExt pos
              | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
              | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
            (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) →
            ∃! out : (Fin cap → Bool) × (Fin cap → ℕ) × (Fin cap → Bool),
              let actRec := out.1
              let keyRec := out.2.1
              let bitRec := out.2.2
              (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
              (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
                actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
              (∀ s, srcAct s = true →
                ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
              (∀ i : Fin cap, actRec i = true →
                ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)) ∧
       (∀ (K : Type) [Field K] (T_cells W_hdr R_out R_in cap B_v B_p B_pos : ℕ),
          T_cells ≤ 2 ^ B_v → W_hdr ≤ 2 ^ B_p → cap < 2 ^ B_pos →
          let hdrSecW : ℕ := T_cells * (1 + W_hdr)
          let extSecW : ℕ := T_cells * B_pos + 2 * cap
          let outRunW : ℕ := B_pos + B_v + B_p
          let outSecW : ℕ := R_out * outRunW + 2 * cap
          let inRunW : ℕ := B_pos + B_v + B_p
          let inSecW : ℕ := R_in * inRunW + 2 * cap
          let recW : ℕ := 1 + (B_v + B_p) + 1
          let recSecW : ℕ := cap * recW
          let totW : ℕ := hdrSecW + extSecW + outSecW + inSecW + recSecW
          let k_asm : ℕ := max 1 (Nat.clog 2 (T_cells * W_hdr + T_cells + R_out + R_in + 4 * cap))
          let slotPortAssembleFun : (Fin totW → Bool) → K := fun x =>
            let actC (c : Fin T_cells) : Bool :=
              x ⟨c.1 * (1 + W_hdr), by
                have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
            let hdrBit (c : Fin T_cells) (j : Fin W_hdr) : Bool :=
              x ⟨c.1 * (1 + W_hdr) + 1 + j.1, by
                have h1 : (c.1 + 1) * (1 + W_hdr) ≤ T_cells * (1 + W_hdr) := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, hdrSecW] at h1 ⊢; omega⟩
            let extLen (c : Fin T_cells) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                x ⟨hdrSecW + c.1 * B_pos + b.1, by
                  have h1 : (c.1 + 1) * B_pos ≤ T_cells * B_pos := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, extSecW] at h1 ⊢; omega⟩
            let actExt (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2, by dsimp only [totW, extSecW]; omega⟩
            let valExt (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + T_cells * B_pos + pos.1 * 2 + 1, by dsimp only [totW, extSecW]; omega⟩
            let outLen (r : Fin R_out) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                x ⟨hdrSecW + extSecW + r.1 * outRunW + b.1, by
                  have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
            let outCell (r : Fin R_out) : ℕ :=
              bitsToNat fun b : Fin B_v =>
                x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + b.1, by
                  have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
            let outBase (r : Fin R_out) : ℕ :=
              bitsToNat fun b : Fin B_p =>
                x ⟨hdrSecW + extSecW + r.1 * outRunW + B_pos + B_v + b.1, by
                  have h1 : (r.1 + 1) * outRunW ≤ R_out * outRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, outSecW, outRunW] at h1 ⊢; omega⟩
            let actOut (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2, by dsimp only [totW, outSecW]; omega⟩
            let valOut (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + R_out * outRunW + pos.1 * 2 + 1, by dsimp only [totW, outSecW]; omega⟩
            let inLen (r : Fin R_in) : ℕ :=
              bitsToNat fun b : Fin B_pos =>
                x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + b.1, by
                  have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
            let inCell (r : Fin R_in) : ℕ :=
              bitsToNat fun b : Fin B_v =>
                x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + b.1, by
                  have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
            let inBase (r : Fin R_in) : ℕ :=
              bitsToNat fun b : Fin B_p =>
                x ⟨hdrSecW + extSecW + outSecW + r.1 * inRunW + B_pos + B_v + b.1, by
                  have h1 : (r.1 + 1) * inRunW ≤ R_in * inRunW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, inSecW, inRunW] at h1 ⊢; omega⟩
            let actIn (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2, by dsimp only [totW, inSecW]; omega⟩
            let valIn (pos : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + R_in * inRunW + pos.1 * 2 + 1, by dsimp only [totW, inSecW]; omega⟩
            let actRec (i : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW, by
                have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
            let keyRec (i : Fin cap) : ℕ :=
              bitsToNat fun b : Fin (B_v + B_p) =>
                x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + b.1, by
                  have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
            let bitRec (i : Fin cap) : Bool :=
              x ⟨hdrSecW + extSecW + outSecW + inSecW + i.1 * recW + 1 + (B_v + B_p), by
                have h1 : (i.1 + 1) * recW ≤ cap * recW := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totW, recSecW, recW] at h1 ⊢; omega⟩
            let prefExt (c : Fin T_cells) : ℕ :=
              ∑ c' ∈ Finset.univ.filter (fun c' : Fin T_cells => c'.1 < c.1), extLen c'
            let totExt : ℕ := ∑ c : Fin T_cells, extLen c
            let prefOut (r : Fin R_out) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_out => r'.1 < r.1), outLen r'
            let totOut : ℕ := ∑ r : Fin R_out, outLen r
            let prefIn (r : Fin R_in) : ℕ :=
              ∑ r' ∈ Finset.univ.filter (fun r' : Fin R_in => r'.1 < r.1), inLen r'
            let totInW : ℕ := ∑ r : Fin R_in, inLen r
            let srcKey :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → ℕ := fun s =>
              match s with
              | Sum.inl (c, j) => c.1 + 2 ^ B_v * j.1
              | Sum.inr (Sum.inl pos) =>
                  if h : ∃ c : Fin T_cells, prefExt c ≤ pos.1 ∧ pos.1 < prefExt c + extLen c then
                    let c := Classical.choose h
                    c.1 + 2 ^ B_v * (W_hdr + (pos.1 - prefExt c))
                  else 0
              | Sum.inr (Sum.inr (Sum.inl pos)) =>
                  if h : ∃ r : Fin R_out, prefOut r ≤ pos.1 ∧ pos.1 < prefOut r + outLen r then
                    let r := Classical.choose h
                    outCell r + 2 ^ B_v * (outBase r + (pos.1 - prefOut r))
                  else 0
              | Sum.inr (Sum.inr (Sum.inr pos)) =>
                  if h : ∃ r : Fin R_in, prefIn r ≤ pos.1 ∧ pos.1 < prefIn r + inLen r then
                    let r := Classical.choose h
                    inCell r + 2 ^ B_v * (inBase r + (pos.1 - prefIn r))
                  else 0
            let srcAct :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, _) => actC c
              | Sum.inr (Sum.inl pos) => decide (pos.1 < totExt)
              | Sum.inr (Sum.inr (Sum.inl pos)) => decide (pos.1 < totOut)
              | Sum.inr (Sum.inr (Sum.inr pos)) => decide (pos.1 < totInW)
            let srcBit :
                (Fin T_cells × Fin W_hdr) ⊕ Fin cap ⊕ Fin cap ⊕ Fin cap → Bool := fun s =>
              match s with
              | Sum.inl (c, j) => hdrBit c j
              | Sum.inr (Sum.inl pos) => valExt pos
              | Sum.inr (Sum.inr (Sum.inl pos)) => valOut pos
              | Sum.inr (Sum.inr (Sum.inr pos)) => valIn pos
            if totExt ≤ cap ∧ totOut ≤ cap ∧ totInW ≤ cap ∧
               (∀ pos : Fin cap, actExt pos = decide (pos.1 < totExt)) ∧
               (∀ pos : Fin cap, actOut pos = decide (pos.1 < totOut)) ∧
               (∀ pos : Fin cap, actIn pos = decide (pos.1 < totInW)) ∧
               (∀ (c : Fin T_cells) (q : ℕ), q < extLen c → W_hdr + q < 2 ^ B_p) ∧
               (∀ (r : Fin R_out) (q : ℕ), q < outLen r → outBase r + q < 2 ^ B_p) ∧
               (∀ (r : Fin R_in) (q : ℕ), q < inLen r → inBase r + q < 2 ^ B_p) ∧
               (∀ s₁ s₂, srcAct s₁ = true → srcAct s₂ = true → srcKey s₁ = srcKey s₂ → s₁ = s₂) ∧
               (∀ i : Fin cap, actRec i = false → keyRec i = 0 ∧ bitRec i = false) ∧
               (∀ (i : Fin cap) (hi : i.1 + 1 < cap), actRec ⟨i.1 + 1, hi⟩ = true →
                 actRec i = true ∧ keyRec i < keyRec ⟨i.1 + 1, hi⟩) ∧
               (∀ s, srcAct s = true →
                 ∃ i : Fin cap, actRec i = true ∧ keyRec i = srcKey s ∧ bitRec i = srcBit s) ∧
               (∀ i : Fin cap, actRec i = true →
                 ∃ s, srcAct s = true ∧ srcKey s = keyRec i ∧ srcBit s = bitRec i)
            then 1 else 0
          netVol K slotPortAssembleFun ≤
            C_asm * 2 ^ k_asm * (k_asm + 1) ^ 2 * (B_v + B_p + B_pos + k_asm + 2))) := by
  sorry

end SimpleOmega94
