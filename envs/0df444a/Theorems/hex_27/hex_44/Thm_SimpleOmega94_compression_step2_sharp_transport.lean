-- Prove2me | Theorems.hex_27.hex_44.Thm_SimpleOmega94_compression_step2_sharp_transport
-- name    : SimpleOmega94.compression_step2_sharp_transport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T03:07:21.110482+00:00
-- url     : https://prove2.me/theorems/2744e6a5-2688-529d-bbd9-44eaa726da50
-- title:
--   Sharp Step-2 Global Multi-Slot Wide-Chunk Stream Transport
-- statement:
--   There exists a universal constant $C_{\mathrm{tr}} \ge 1$ with the following property. Let $K$ be any field, $a \ge 2$, $C_{\mathrm{rt}} > 0$, $\zeta > 0$, and suppose that for every $N_{\mathrm{src}}, N_{\mathrm{dst}}, w \in \mathbb{N}$ satisfying $h_c^a \le w + 1$ (where $M = \max(1, N_{\mathrm{src}}, N_{\mathrm{dst}})$ and $h_c = \max(1, \lceil \log_2 M \rceil)$), the active bijection indicator function on $(N_{\mathrm{src}} + N_{\mathrm{dst}})(w + 1)$ bits has trivalent tensor-network volume at most $C_{\mathrm{rt}} M (w + 1) h_c^\zeta$.
--
--   Let $S_{\mathrm{src}}, S_{\mathrm{dst}} \in \mathbb{N}$ be numbers of source and destination slots with capacities $\mathrm{cap}_{\mathrm{src}}(i)$ and $\mathrm{cap}_{\mathrm{dst}}(j)$, local channel counts $D_{\mathrm{out}}, D_{\mathrm{in}}$, chunk width $w_{\mathrm{chk}} \ge 1$, and bit-widths $B_{s,\mathrm{out}}, B_{s,\mathrm{in}}, B_e, B_{\mathrm{pos}}$ satisfying $D_{\mathrm{out}} \le 2^{B_{s,\mathrm{out}}}$, $D_{\mathrm{in}} \le 2^{B_{s,\mathrm{in}}}$, $\mathrm{cap}_{\mathrm{src}}(i) + w_{\mathrm{chk}} + D_{\mathrm{out}} < 2^{B_{\mathrm{pos}}}$, and $\mathrm{cap}_{\mathrm{dst}}(j) + w_{\mathrm{chk}} + D_{\mathrm{in}} < 2^{B_{\mathrm{pos}}}$. Define the per-slot chunk budgets
--   $$K_{\mathrm{out}}(i) = \left\lfloor \frac{\mathrm{cap}_{\mathrm{src}}(i) + w_{\mathrm{chk}} - 1}{w_{\mathrm{chk}}} \right\rfloor + D_{\mathrm{out}}, \qquad K_{\mathrm{in}}(j) = \left\lfloor \frac{\mathrm{cap}_{\mathrm{dst}}(j) + w_{\mathrm{chk}} - 1}{w_{\mathrm{chk}}} \right\rfloor + D_{\mathrm{in}},$$
--   total chunk counts $N_{\mathrm{src},\mathrm{chk}} = \sum_i K_{\mathrm{out}}(i)$, $N_{\mathrm{dst},\mathrm{chk}} = \sum_j K_{\mathrm{in}}(j)$, $M_{\mathrm{st}} = \max(1, N_{\mathrm{src},\mathrm{chk}}, N_{\mathrm{dst},\mathrm{chk}})$, $h_{\mathrm{st}} = \max(1, \lceil \log_2 M_{\mathrm{st}} \rceil)$, and assume the wide-chunk condition $h_{\mathrm{st}}^a \le B_e + 2 B_{\mathrm{pos}} + w_{\mathrm{chk}} + 1$. Set the bit-level and chunk-level Batcher exponents separately to
--   $$k_{\mathrm{src}}(i) = \max\bigl(1, \lceil \log_2(D_{\mathrm{out}} + \mathrm{cap}_{\mathrm{src}}(i) + K_{\mathrm{out}}(i) w_{\mathrm{chk}}) \rceil\bigr), \quad k_{\mathrm{chk},\mathrm{out}}(i) = \max\bigl(1, \lceil \log_2(D_{\mathrm{out}} + K_{\mathrm{out}}(i)) \rceil\bigr),$$
--   $$k_{\mathrm{dst}}(j) = \max\bigl(1, \lceil \log_2(D_{\mathrm{in}} + \mathrm{cap}_{\mathrm{dst}}(j) + K_{\mathrm{in}}(j) w_{\mathrm{chk}}) \rceil\bigr), \quad k_{\mathrm{chk},\mathrm{in}}(j) = \max\bigl(1, \lceil \log_2(D_{\mathrm{in}} + K_{\mathrm{in}}(j)) \rceil\bigr).$$
--
--   Then there exists a trivalent tensor network $N$ over $K$ on the concatenated descriptor and bit-record boundary of total width $\mathrm{totIn}$ such that:
--   1. **Exact transport evaluation:** Whenever all active outgoing stream edge IDs $\mathrm{edgeIdOut}(i, d)$ (with $\mathrm{lenOut}(i, d) > 0$) are pairwise distinct, $N(x) = 1$ if and only if every source and destination slot's bit records exactly match the contiguous prefix-sum stream layout (with zeroed inactive records), all active incoming stream edge IDs are pairwise distinct, and the active outgoing and incoming streams match bijectively by edge ID with identical lengths and identical bit-for-bit payloads; otherwise $N(x) = 0$.
--   2. **Sharp size bound (decoupling $B_e$ from bit capacities):** The size of $N$ satisfies
--   $$\mathrm{size}(N) \le C_{\mathrm{tr}} \Biggl(\sum_{i} \Bigl(2^{k_{\mathrm{src}}(i)}(k_{\mathrm{src}}(i)+1)^2(B_{s,\mathrm{out}} + B_{\mathrm{pos}} + k_{\mathrm{src}}(i) + 2) + 2^{k_{\mathrm{chk},\mathrm{out}}(i)}(k_{\mathrm{chk},\mathrm{out}}(i)+1)^2(B_e + B_{\mathrm{pos}} + k_{\mathrm{chk},\mathrm{out}}(i) + 2) + (D_{\mathrm{out}} + K_{\mathrm{out}}(i) + 1)(B_{\mathrm{pos}} + 1)^2\Bigr)$$
--   $$\quad + \sum_{j} \Bigl(2^{k_{\mathrm{dst}}(j)}(k_{\mathrm{dst}}(j)+1)^2(B_{s,\mathrm{in}} + B_{\mathrm{pos}} + k_{\mathrm{dst}}(j) + 2) + 2^{k_{\mathrm{chk},\mathrm{in}}(j)}(k_{\mathrm{chk},\mathrm{in}}(j)+1)^2(B_e + B_{\mathrm{pos}} + k_{\mathrm{chk},\mathrm{in}}(j) + 2) + (D_{\mathrm{in}} + K_{\mathrm{in}}(j) + 1)(B_{\mathrm{pos}} + 1)^2\Bigr) + \mathrm{totIn} + 1$$
--   $$\quad + C_{\mathrm{rt}} M_{\mathrm{st}} (B_e + 2 B_{\mathrm{pos}} + w_{\mathrm{chk}} + 1) h_{\mathrm{st}}^\zeta \Biggr).$$

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Sharp Step-2 Global Multi-Slot Wide-Chunk Stream Transport (`compression_step2_sharp_transport`):**
Exact refinement of `compression_step2_transport` Part 2 separating the bit-level Batcher exponent
`k_src i := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))` (carrying ONLY local channel
and offset widths `B_s_out + B_pos`) from the chunk-level Batcher exponent
`k_chk_out i := max 1 (Nat.clog 2 (D_out + K_out i))` (carrying the global edge ID width `B_e`),
eliminating the spurious `cap_src i * B_e` cross-term. -/
theorem compression_step2_sharp_transport :
    ∃ C_tr : ℕ, 1 ≤ C_tr ∧
      ∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
        (∀ (N_src N_dst w : ℕ),
          let M : ℕ := max 1 (max N_src N_dst)
          let h_c : ℕ := max 1 (Nat.clog 2 M)
          h_c ^ a ≤ w + 1 →
          let activeBijFun : (Fin ((N_src + N_dst) * (w + 1)) → Bool) → K := fun input =>
            let act_out (i : Fin N_src) : Bool :=
              input ⟨i.1 * (w + 1), by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_out (i : Fin N_src) (b : Fin w) : Bool :=
              input ⟨i.1 * (w + 1) + 1 + b.1, by
                have := Nat.mul_le_mul_right (w + 1) (Nat.succ_le_of_lt i.2)
                have : (i.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let act_in (j : Fin N_dst) : Bool :=
              input ⟨(N_src + j.1) * (w + 1), by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            let pay_in (j : Fin N_dst) (b : Fin w) : Bool :=
              input ⟨(N_src + j.1) * (w + 1) + 1 + b.1, by
                have : (N_src + j.1 + 1) * (w + 1) ≤ (N_src + N_dst) * (w + 1) :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega⟩
            if ∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1 then 1 else 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (S_src S_dst : ℕ) (cap_src : Fin S_src → ℕ) (cap_dst : Fin S_dst → ℕ)
          (D_out D_in w_chk B_s_out B_s_in B_e B_pos : ℕ),
          1 ≤ w_chk →
          D_out ≤ 2 ^ B_s_out → D_in ≤ 2 ^ B_s_in →
          (∀ i : Fin S_src, cap_src i + w_chk + D_out < 2 ^ B_pos) →
          (∀ j : Fin S_dst, cap_dst j + w_chk + D_in < 2 ^ B_pos) →
          let K_out (i : Fin S_src) : ℕ := (cap_src i + w_chk - 1) / w_chk + D_out
          let K_in (j : Fin S_dst) : ℕ := (cap_dst j + w_chk - 1) / w_chk + D_in
          let N_src_chk : ℕ := ∑ i : Fin S_src, K_out i
          let N_dst_chk : ℕ := ∑ j : Fin S_dst, K_in j
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + 2 * B_pos + w_chk + 1 →
          let bitRecOutW : ℕ := 1 + B_s_out + B_pos + 1
          let bitRecInW : ℕ := 1 + B_s_in + B_pos + 1
          let srcSlotW (i : Fin S_src) : ℕ := D_out * (B_e + B_pos) + cap_src i * bitRecOutW
          let dstSlotW (j : Fin S_dst) : ℕ := D_in * (B_e + B_pos) + cap_dst j * bitRecInW
          let srcOff (i : Fin S_src) : ℕ :=
            ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i'
          let dstOff (j : Fin S_dst) : ℕ :=
            ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j'
          let totSrcW : ℕ := ∑ i : Fin S_src, srcSlotW i
          let totDstW : ℕ := ∑ j : Fin S_dst, dstSlotW j
          let totIn : ℕ := totSrcW + totDstW
          let k_src (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + cap_src i + K_out i * w_chk))
          let k_dst (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + cap_dst j + K_in j * w_chk))
          let k_chk_out (i : Fin S_src) : ℕ := max 1 (Nat.clog 2 (D_out + K_out i))
          let k_chk_in (j : Fin S_dst) : ℕ := max 1 (Nat.clog 2 (D_in + K_in j))
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let hSrcOff : ∀ i : Fin S_src, srcOff i + srcSlotW i ≤ totSrcW := fun i => by
                have hsplit : totSrcW =
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => i'.1 < i.1), srcSlotW i') +
                    (∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), srcSlotW i') := by
                  dsimp only [totSrcW]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : srcSlotW i ≤
                    ∑ i' ∈ Finset.univ.filter (fun i' : Fin S_src => ¬ (i'.1 < i.1)), srcSlotW i' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩)
                dsimp only [srcOff]; omega
              let hDstOff : ∀ j : Fin S_dst, dstOff j + dstSlotW j ≤ totDstW := fun j => by
                have hsplit : totDstW =
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => j'.1 < j.1), dstSlotW j') +
                    (∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), dstSlotW j') := by
                  dsimp only [totDstW]; exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                have hge : dstSlotW j ≤
                    ∑ j' ∈ Finset.univ.filter (fun j' : Fin S_dst => ¬ (j'.1 < j.1)), dstSlotW j' :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩)
                dsimp only [dstOff]; omega
              let edgeIdOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨srcOff i + d.1 * (B_e + B_pos) + b.1, by
                    have ho := hSrcOff i
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW] at ho ⊢; omega⟩
              let lenOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨srcOff i + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have ho := hSrcOff i
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_out * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW] at ho ⊢; omega⟩
              let actBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW, by
                  have ho := hSrcOff i
                  have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let strBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ :=
                bitsToNat fun b : Fin B_s_out =>
                  x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + b.1, by
                    have ho := hSrcOff i
                    have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let offBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + b.1, by
                    have ho := hSrcOff i
                    have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let valBitOut (i : Fin S_src) (pos : Fin (cap_src i)) : Bool :=
                x ⟨srcOff i + D_out * (B_e + B_pos) + pos.1 * bitRecOutW + 1 + B_s_out + B_pos, by
                  have ho := hSrcOff i
                  have h1 : (pos.1 + 1) * bitRecOutW ≤ cap_src i * bitRecOutW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, srcSlotW, bitRecOutW] at ho h1 ⊢; omega⟩
              let edgeIdIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + b.1, by
                    have ho := hDstOff j
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW] at ho ⊢; omega⟩
              let lenIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totSrcW + dstOff j + d.1 * (B_e + B_pos) + B_e + b.1, by
                    have ho := hDstOff j
                    have h1 : (d.1 + 1) * (B_e + B_pos) ≤ D_in * (B_e + B_pos) :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW] at ho ⊢; omega⟩
              let actBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW, by
                  have ho := hDstOff j
                  have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let strBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ :=
                bitsToNat fun b : Fin B_s_in =>
                  x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + b.1, by
                    have ho := hDstOff j
                    have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let offBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : ℕ :=
                bitsToNat fun b : Fin B_pos =>
                  x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + b.1, by
                    have ho := hDstOff j
                    have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                      Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let valBitIn (j : Fin S_dst) (pos : Fin (cap_dst j)) : Bool :=
                x ⟨totSrcW + dstOff j + D_in * (B_e + B_pos) + pos.1 * bitRecInW + 1 + B_s_in + B_pos, by
                  have ho := hDstOff j
                  have h1 : (pos.1 + 1) * bitRecInW ≤ cap_dst j * bitRecInW :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, dstSlotW, bitRecInW] at ho h1 ⊢; omega⟩
              let prefOut (i : Fin S_src) (d : Fin D_out) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_out => d'.1 < d.1), lenOut i d'
              let totLenOut (i : Fin S_src) : ℕ := ∑ d : Fin D_out, lenOut i d
              let prefIn (j : Fin S_dst) (d : Fin D_in) : ℕ :=
                ∑ d' ∈ Finset.univ.filter (fun d' : Fin D_in => d'.1 < d.1), lenIn j d'
              let totLenIn (j : Fin S_dst) : ℕ := ∑ d : Fin D_in, lenIn j d
              (∀ i₁ d₁ i₂ d₂, 0 < lenOut i₁ d₁ → 0 < lenOut i₂ d₂ →
                edgeIdOut i₁ d₁ = edgeIdOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
              N.eval x =
                if (∀ i : Fin S_src,
                      totLenOut i ≤ cap_src i ∧
                      ∀ pos : Fin (cap_src i),
                        if pos.1 < totLenOut i then
                          actBitOut i pos = true ∧
                          ∃ d : Fin D_out, prefOut i d ≤ pos.1 ∧ pos.1 < prefOut i d + lenOut i d ∧
                            strBitOut i pos = d.1 ∧ offBitOut i pos = pos.1 - prefOut i d
                        else
                          actBitOut i pos = false ∧ strBitOut i pos = 0 ∧
                          offBitOut i pos = 0 ∧ valBitOut i pos = false) ∧
                   (∀ j : Fin S_dst,
                      totLenIn j ≤ cap_dst j ∧
                      ∀ pos : Fin (cap_dst j),
                        if pos.1 < totLenIn j then
                          actBitIn j pos = true ∧
                          ∃ d : Fin D_in, prefIn j d ≤ pos.1 ∧ pos.1 < prefIn j d + lenIn j d ∧
                            strBitIn j pos = d.1 ∧ offBitIn j pos = pos.1 - prefIn j d
                        else
                          actBitIn j pos = false ∧ strBitIn j pos = 0 ∧
                          offBitIn j pos = 0 ∧ valBitIn j pos = false) ∧
                   (∀ j₁ d₁ j₂ d₂, 0 < lenIn j₁ d₁ → 0 < lenIn j₂ d₂ →
                      edgeIdIn j₁ d₁ = edgeIdIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) ∧
                   (∀ i d, 0 < lenOut i d →
                      ∃ j d', 0 < lenIn j d' ∧
                        edgeIdIn j d' = edgeIdOut i d ∧ lenIn j d' = lenOut i d ∧
                        ∀ q : ℕ, q < lenOut i d →
                          ∃ (h1 : prefIn j d' + q < cap_dst j) (h2 : prefOut i d + q < cap_src i),
                            valBitIn j ⟨prefIn j d' + q, h1⟩ = valBitOut i ⟨prefOut i d + q, h2⟩) ∧
                   (∀ j d', 0 < lenIn j d' →
                      ∃ i d, 0 < lenOut i d ∧
                        edgeIdOut i d = edgeIdIn j d' ∧ lenOut i d = lenIn j d')
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_tr : ℝ) *
                (((∑ i : Fin S_src,
                    (2 ^ k_src i * (k_src i + 1) ^ 2 * (B_s_out + B_pos + k_src i + 2) +
                     2 ^ k_chk_out i * (k_chk_out i + 1) ^ 2 * (B_e + B_pos + k_chk_out i + 2) +
                     (D_out + K_out i + 1) * (B_pos + 1) ^ 2) +
                  ∑ j : Fin S_dst,
                    (2 ^ k_dst j * (k_dst j + 1) ^ 2 * (B_s_in + B_pos + k_dst j + 2) +
                     2 ^ k_chk_in j * (k_chk_in j + 1) ^ 2 * (B_e + B_pos + k_chk_in j + 2) +
                     (D_in + K_in j + 1) * (B_pos + 1) ^ 2) +
                  totIn + 1 : ℕ) : ℝ) +
                 C_rt * (M_st : ℝ) *
                   ((B_e + 2 * B_pos + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ) := by
  sorry

end SimpleOmega94
