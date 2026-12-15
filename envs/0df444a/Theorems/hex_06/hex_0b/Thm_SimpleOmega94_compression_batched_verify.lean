-- Prove2me | Theorems.hex_06.hex_0b.Thm_SimpleOmega94_compression_batched_verify
-- name    : SimpleOmega94.compression_batched_verify
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-15T04:33:45.843541+00:00
-- url     : https://prove2.me/theorems/060bc69d-6d11-538d-b3b9-37e337a4ba7a
-- title:
--   Step-2 Batched Local-Rule Compiler, Dynamic XOR-Shift Butterfly, and Fixed-Length Message Router
-- statement:
--   We establish three general trivalent tensor-network building blocks used in Step 2 of Proposition 7.6 (network compression) to verify local transition rules, dynamic XOR-shifted layers, and fixed-length inter-position messages without requiring circuit-size bounds on the underlying local truth tables:
--
--   There exists a universal constant $C_{\mathrm{bv}} \ge 1$ such that:
--
--   1. **Universal batched table compiler:** Given a base field $k$ satisfying the wide-routing volume bound for $\mathrm{Tag}(h, w)$, there exist constants $\kappa \in (0, 1)$ and $C_{\mathrm{lk}} > 0$ such that for every extension field $K / k$, every $M, u \in \mathbb{N}$, and **any** function $f : \{0, 1\}^u \to K$ admitting a unit input $z_0$ with $f(z_0) = 1$, there is a trivalent tensor network $N$ over $K$ of arity $M u$ evaluating the $M$-fold tensor power
--      $$N(x_0, \dots, x_{M-1}) = \prod_{i=0}^{M-1} f(x_i)$$
--      with total size
--      $$\mathrm{size}(N) \le C_{\mathrm{bv}} C_{\mathrm{lk}} (M + 2^u) (1 + u)^{1 + \kappa} + C_{\mathrm{bv}} (M u + 2^u u + 1).$$
--
--   2. **Dynamic $\mu$-stage XOR-shift butterfly:** For every field $K$ and integers $\mu, W \ge 0$, there is a trivalent tensor network $N$ on $(\tau \in \{0, 1\}^\mu, \mathrm{arrIn}, \mathrm{arrOut} \in (\{0, 1\}^W)^{2^\mu})$ computing the exact indicator
--      $$N(\tau, \mathrm{arrIn}, \mathrm{arrOut}) = \mathbf{1}\bigl[\forall i < 2^\mu,\; \mathrm{arrOut}[i] = \mathrm{arrIn}[i \oplus \tau]\bigr]$$
--      with size $\mathrm{size}(N) \le C_{\mathrm{bv}} \bigl(2^\mu (\mu + 1) W + \mu + 1\bigr)$.
--
--   3. **Fixed-length dynamic inter-position message router:** Given the active-bijection routing hypothesis with parameters $(a, C_{\mathrm{rt}}, \zeta)$, for any source/destination counts $(H_{\mathrm{src}}, H_{\mathrm{dst}})$, slot fanouts $(D_{\mathrm{out}}, D_{\mathrm{in}})$, message length $L_{\mathrm{msg}}$, chunk width $w_{\mathrm{chk}} \ge 1$ ($K_{\mathrm{chk}} = \max(1, \lceil L_{\mathrm{msg}} / w_{\mathrm{chk}} \rceil) \le 2^{B_c}$), and edge-ID width $B_e$ satisfying $h_{\mathrm{st}}^a \le B_e + B_c + w_{\mathrm{chk}} + 1$, there exists a trivalent tensor network $N$ over $K$ which, on every input with injective active edge IDs on both sides, computes the exact indicator that the active outgoing records $(\mathrm{eidOut}, \mathrm{msgOut})$ match the active incoming records $(\mathrm{eidIn}, \mathrm{msgIn})$ bijectively with identical payloads, in size
--      $$\mathrm{size}(N) \le C_{\mathrm{bv}}\Bigl((H_{\mathrm{src}} D_{\mathrm{out}} + H_{\mathrm{dst}} D_{\mathrm{in}})\bigl(\mathrm{recW} + K_{\mathrm{chk}}(B_e + B_c + w_{\mathrm{chk}} + 1)\bigr) + 1 + C_{\mathrm{rt}} M_{\mathrm{st}} (B_e + B_c + w_{\mathrm{chk}} + 1) h_{\mathrm{st}}^\zeta\Bigr).$$
--
--   Together, these three primitives allow the Proposition 7.6 compression verifier to check arbitrary $O(\log \ell)$-arity local transition rules via batched lookup, route dynamic XOR-shifted witness layers in linear-times-$\mu$ volume, and route fixed-width messages between positions via wide routing.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Step-2 Batched Local-Rule, Dynamic XOR-Butterfly, and Fixed-Length Edge Router
(`compression_batched_verify`):**
Provides the four core trivalent-network building blocks used in Step 2 of Proposition 7.6 to
verify `local_arity_concentration` and `halving_beat_local` transitions in volume `≪ m d h^{-a}`:
1. **Universal batched table compiler (`batchTableNet`):** Given `hWide` over `k` (`κ ∈ (0, 1)`
   from `sorting_and_batched_lookup`), any `K / k`, any `u ≥ 1`, any `f : (Fin u → Bool) → K`
   having a unit input `z₀` with `f z₀ = 1`, and any `M ≥ 1`, compiles `M` independent copies of
   `f` into a trivalent `K`-network of size `≤ C * (M + 2^u) * (1 + u)^(1 + κ)` (needing zero
   circuit-size hypothesis on `f`!).
2. **Dynamic `μ`-stage XOR-shift butterfly (`xorButterflyNet`):** Compiles the exact indicator
   `∀ i : Fin (2^μ), arrOut i = arrIn (i ⊕ τ)` for a dynamic `μ`-bit mask `τ` and `W`-bit records
   into a trivalent `K`-network of size `≤ C * (2^μ * (μ + 1) * W + μ + 1)`.
3. **Fixed-length dynamic inter-position message router (`fixedEdgeRouteNet`):** Given the wide
   `activeBijFun` hypothesis (`a, C_rt, ζ`), routes `D_out` fixed-length `L_msg`-bit outgoing
   messages per source processor (`Fin H_src`) to `D_in` fixed-length `L_msg`-bit incoming slots
   per destination processor (`Fin H_dst`) matched by `(act, edgeId : Fin B_e → Bool)` in trivalent
   size `≤ C * ((H_src * D_out + H_dst * D_in) * (L_msg + K_chk * (B_e + B_c + w_chk + 1)) + 1 +
   C_rt * M_st * (B_e + B_c + w_chk + 1) * h_st^ζ)`. -/
theorem compression_batched_verify :
    ∃ C_bv : ℕ, 1 ≤ C_bv ∧
      -- =======================================================================
      -- PART 1: Universal batched table compiler (`batchTableNet`)
      -- =======================================================================
      (∀ (k : Type) [Field k],
        (∀ ζ : ℝ, 0 < ζ →
          ∃ (a : ℕ) (C : ℝ), 2 ≤ a ∧ 0 < C ∧
            ∀ h w : ℕ, 1 ≤ h → h ^ a ≤ w →
              (netVol k (tagFun k h w) : ℝ) ≤ C * (2 ^ h : ℝ) * (w : ℝ) * (h : ℝ) ^ ζ) →
        ∃ (κ C_lk : ℝ), 0 < κ ∧ κ < 1 ∧ 0 < C_lk ∧
          ∀ (K : Type) [Field K], (k →+* K) →
            ∀ (M u : ℕ) (f : (Fin u → Bool) → K),
              (∃ z₀ : Fin u → Bool, f z₀ = 1) →
              ∃ N : TensorNet K (M * u),
                (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
                (∀ x : Fin (M * u) → Bool,
                  N.eval x =
                    ∏ i : Fin M,
                      f fun b : Fin u =>
                        x ⟨i.1 * u + b.1, by
                          have h1 : (i.1 + 1) * u ≤ M * u := Nat.mul_le_mul_right u (Nat.succ_le_of_lt i.2)
                          rw [Nat.add_mul, one_mul] at h1; omega⟩) ∧
                (N.size : ℝ) ≤
                  (C_bv : ℝ) * C_lk * ((M + 2 ^ u : ℕ) : ℝ) * ((1 + (u : ℝ)) ^ (1 + κ)) +
                  (C_bv : ℝ) * ((M * u + 2 ^ u * u + 1 : ℕ) : ℝ)) ∧
      -- =======================================================================
      -- PART 2: Dynamic `μ`-stage XOR-shift butterfly (`xorButterflyNet`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (μ W : ℕ),
        let totIn : ℕ := μ + 2 ^ μ * W + 2 ^ μ * W
        ∃ N : TensorNet K totIn,
          (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
          (∀ x : Fin totIn → Bool,
            let τ : Fin μ → Bool := fun j => x ⟨j.1, by dsimp only [totIn]; omega⟩
            let arrIn (i : Fin (2 ^ μ)) (b : Fin W) : Bool :=
              x ⟨μ + i.1 * W + b.1, by
                have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
            let arrOut (i : Fin (2 ^ μ)) (b : Fin W) : Bool :=
              x ⟨μ + 2 ^ μ * W + i.1 * W + b.1, by
                have h1 : (i.1 + 1) * W ≤ 2 ^ μ * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt i.2)
                rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn]; omega⟩
            let xorIdx (i : Fin (2 ^ μ)) : Fin (2 ^ μ) :=
              ⟨i.1 ^^^ (bitsToNat τ % 2 ^ μ),
                Nat.xor_lt_two_pow i.2 (Nat.mod_lt _ (Nat.two_pow_pos μ))⟩
            N.eval x =
              if ∀ (i : Fin (2 ^ μ)) (b : Fin W), arrOut i b = arrIn (xorIdx i) b
              then 1 else 0) ∧
          N.size ≤ C_bv * (2 ^ μ * (μ + 1) * W + μ + 1)) ∧
      -- =======================================================================
      -- PART 3: Fixed-length dynamic inter-position router (`fixedEdgeRouteNet`)
      -- =======================================================================
      (∀ (K : Type) [Field K] (a : ℕ) (C_rt ζ : ℝ), 2 ≤ a → 0 < C_rt → 0 < ζ →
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
            @ite K (∃ e : { i : Fin N_src // act_out i = true } ≃ { j : Fin N_dst // act_in j = true },
                ∀ i, pay_in (e i).1 = pay_out i.1) (Classical.propDecidable _) 1 0
          (netVol K activeBijFun : ℝ) ≤
            C_rt * (M : ℝ) * ((w + 1 : ℕ) : ℝ) * (h_c : ℝ) ^ ζ) →
        ∀ (H_src H_dst D_out D_in L_msg w_chk B_e B_c : ℕ),
          1 ≤ w_chk →
          let K_chk : ℕ := max 1 ((L_msg + w_chk - 1) / w_chk)
          K_chk ≤ 2 ^ B_c →
          let N_src_chk : ℕ := H_src * D_out * K_chk
          let N_dst_chk : ℕ := H_dst * D_in * K_chk
          let M_st : ℕ := max 1 (max N_src_chk N_dst_chk)
          let h_st : ℕ := max 1 (Nat.clog 2 M_st)
          h_st ^ a ≤ B_e + B_c + w_chk + 1 →
          let recW : ℕ := 1 + B_e + L_msg
          let totSrc : ℕ := H_src * D_out * recW
          let totDst : ℕ := H_dst * D_in * recW
          let totIn : ℕ := totSrc + totDst
          ∃ N : TensorNet K totIn,
            (∀ v : Fin N.numVerts, N.deg v ≤ 3) ∧
            (∀ x : Fin totIn → Bool,
              let actOut (i : Fin H_src) (d : Fin D_out) : Bool :=
                x ⟨(i.1 * D_out + d.1) * recW, by
                  have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                    have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
              let eidOut (i : Fin H_src) (d : Fin D_out) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨(i.1 * D_out + d.1) * recW + 1 + b.1, by
                    have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                      have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                      rw [Nat.succ_mul] at this; omega
                    have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                      Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
              let msgOut (i : Fin H_src) (d : Fin D_out) (q : Fin L_msg) : Bool :=
                x ⟨(i.1 * D_out + d.1) * recW + 1 + B_e + q.1, by
                  have h0 : i.1 * D_out + d.1 < H_src * D_out := by
                    have := Nat.mul_le_mul_right D_out (Nat.succ_le_of_lt i.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (i.1 * D_out + d.1 + 1) * recW ≤ H_src * D_out * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totSrc, recW] at h1 ⊢; omega⟩
              let actIn (j : Fin H_dst) (d : Fin D_in) : Bool :=
                x ⟨totSrc + (j.1 * D_in + d.1) * recW, by
                  have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                    have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
              let eidIn (j : Fin H_dst) (d : Fin D_in) : ℕ :=
                bitsToNat fun b : Fin B_e =>
                  x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + b.1, by
                    have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                      have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                      rw [Nat.succ_mul] at this; omega
                    have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                      Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                    rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
              let msgIn (j : Fin H_dst) (d : Fin D_in) (q : Fin L_msg) : Bool :=
                x ⟨totSrc + (j.1 * D_in + d.1) * recW + 1 + B_e + q.1, by
                  have h0 : j.1 * D_in + d.1 < H_dst * D_in := by
                    have := Nat.mul_le_mul_right D_in (Nat.succ_le_of_lt j.2)
                    rw [Nat.succ_mul] at this; omega
                  have h1 : (j.1 * D_in + d.1 + 1) * recW ≤ H_dst * D_in * recW :=
                    Nat.mul_le_mul_right recW (Nat.succ_le_of_lt h0)
                  rw [Nat.add_mul, one_mul] at h1; dsimp only [totIn, totDst, recW] at h1 ⊢; omega⟩
              -- Under injective active edge-IDs on both sides, `N.eval x` checks exact bijection + message equality!
              (∀ i₁ d₁ i₂ d₂, actOut i₁ d₁ = true → actOut i₂ d₂ = true →
                eidOut i₁ d₁ = eidOut i₂ d₂ → i₁ = i₂ ∧ d₁ = d₂) →
              (∀ j₁ d₁ j₂ d₂, actIn j₁ d₁ = true → actIn j₂ d₂ = true →
                eidIn j₁ d₁ = eidIn j₂ d₂ → j₁ = j₂ ∧ d₁ = d₂) →
              N.eval x =
                if (∀ i d, actOut i d = true →
                      ∃ j d', actIn j d' = true ∧ eidIn j d' = eidOut i d ∧ msgIn j d' = msgOut i d) ∧
                   (∀ j d', actIn j d' = true →
                      ∃ i d, actOut i d = true ∧ eidOut i d = eidIn j d' ∧ msgOut i d = msgIn j d')
                then 1 else 0) ∧
            (N.size : ℝ) ≤
              (C_bv : ℝ) *
                ((((H_src * D_out + H_dst * D_in) * (recW + K_chk * (B_e + B_c + w_chk + 1)) + 1 : ℕ) : ℝ) +
                  C_rt * (M_st : ℝ) * ((B_e + B_c + w_chk + 1 : ℕ) : ℝ) * (h_st : ℝ) ^ ζ)) := by
  sorry

end SimpleOmega94
