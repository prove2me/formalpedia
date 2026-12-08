-- Prove2me | Theorems.hex_2c.hex_dd.Thm_LatticeLindbladSim_lemma_3_22
-- name    : LatticeLindbladSim.lemma_3_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:24.529431+00:00
-- url     : https://prove2.me/theorems/2cdd35ec-c8c4-51aa-a1bc-dd2c1092e4c0
-- title:
--   Lemma 3.22 — U_in is well defined with Z = 8^p and exactly implementable with poly(n_c, t₀, K, log 1/δ) gates
-- statement:
--   Fix the number of groups $p$. In the setting of Section 3.5.2 with a cutoff $n_c\ge1$ (p. 18) and $t_0Kn_cp\le1$: (a) $\sum_{b\in B^{\le n_c}}G(a,b)\le8^p$ for every $a\in B^{\le n_c}$, with $G(a,b)=(Kt_0)^{|ex(a)\setminus ex(b)|-|ex(b)\setminus ex(a)|}\delta^{|ex(b)\setminus ex(a)|}$ (Eq. (107b)), so $U_{in}$ of Eq. (107) is well defined with $Z=8^p$; (b) there are constants $C,k$ (depending only on $p$) such that some circuit of at most $C(2+n_c+t_0+K+\log(2/\delta))^k$ arbitrary one- and two-qubit gates on the registers $ex(a)$, $ex(b)$ (Definition 3.14) and at most $C(2+n_c+t_0+K+\log(2/\delta))^k$ ancilla qubits implements $U_{in}$ exactly: $U_{in}|ex(a)\rangle|0\rangle|0\rangle_a=8^{-p/2}\sum_{b\in B^{\le n_c}}\sqrt{G(a,b)}|ex(a)\rangle|ex(b)\rangle|0\rangle_a+|\perp_a\rangle$, $(I\otimes I\otimes|0\rangle_a\langle0|)|\perp_a\rangle=0$, for every $a\in B^{\le n_c}$.
--
--   Differences from the source:
--   - reading: 'Z = 8p' (text layer) → Z = 8^p; reason: the page image reads 8^p and the proof of (b) multiplies p factors 1/√8
--   - reading: O(·), poly(·), polylog(·) in Lemma 3.22(b) → ∃ constants C > 0 and k ∈ ℕ (depending only on p), chosen before every other parameter, with cost ≤ C·(2 + Σ arguments)^k; log(1/x) read as log(2/x), log T as log(2T); reason: the standard meaning of a uniform asymptotic bound; the additive constants keep the bound meaningful at the boundary of the parameter range
--   - encoding: U_in|ex(a)⟩|0⟩|0⟩_a = Z^{−1/2}Σ_b √G(a,b)|ex(a)⟩|ex(b)⟩|0⟩_a + |⊥_a⟩ → the amplitudes of U|ex(a),0,0⟩ on every output with ancilla value 0, registers of Definition 3.14 (exEnc); reason: same content; the action on invalid encodings is unconstrained
--   - generalization: Section 3.5.2 setting with O(1)-local h_j, L_j → no locality assumption on h_j, L_j (CollSetting.Admissible without Local); reason: the statement involves no constant depending on the locality and holds for all operators; with locality it is the source statement
-- source:
--   arXiv:2609.36203v1, Lemma 3.22, p. 25

import Mathlib
import Definitions.hex_6a.hex_12.Def_LatticeLindbladSim_Model
import Definitions.hex_f0.hex_9c.Def_LatticeLindbladSim_Dilation
import Definitions.hex_29.hex_26.Def_LatticeLindbladSim_Collision
import Definitions.hex_0b.hex_81.Def_LatticeLindbladSim_Compressed
import Definitions.hex_1b.hex_67.Def_LatticeLindbladSim_Circuits

set_option autoImplicit false

namespace LatticeLindbladSim

attribute [local instance] Classical.propDecidable

/-- **Lemma 3.22** (arXiv:2609.36203v1, p. 25). Fix the number of groups `p`. In the setting of
Section 3.5.2, for every cutoff `n_c ≥ 1` (p. 18), if `t₀ K n_c p ≤ 1` then
(a) `∑_{b ∈ B^{≤n_c}} G(a,b) ≤ 8^p` for every `a ∈ B^{≤n_c}`, so `U_in` of Eq. (107) is well defined with
`Z = 8^p`; and
(b) there are constants `C`, `k` (depending only on `p`) such that some circuit of at most
`C(2 + n_c + t₀ + K + log(2/δ))^k` arbitrary one- and two-qubit gates on the register `ex(a)`, the
register `ex(b)` and at most `C(2 + n_c + t₀ + K + log(2/δ))^k` ancilla qubits implements `U_in`
exactly: `U_in|ex(a)⟩|0⟩|0⟩_a = 8^{−p/2} ∑_{b ∈ B^{≤n_c}} √G(a,b) |ex(a)⟩|ex(b)⟩|0⟩_a + |⊥_a⟩` with
`(I ⊗ I ⊗ |0⟩_a⟨0|)|⊥_a⟩ = 0`, for every `a ∈ B^{≤n_c}` (registers of Definition 3.14). -/
theorem lemma_3_22 (p : ℕ) :
    (∀ (n d : ℕ) (C : CollSetting n d), C.Admissible → C.p = p → ∀ nc : ℕ, 1 ≤ nc →
      C.t0 * C.K * nc * C.p ≤ 1 →
      ∀ a : C.Cfg, C.InB nc a →
        ∑ b ∈ Finset.univ.filter (fun b => C.InB nc b), C.Gab a b ≤ (8 : ℝ) ^ p) ∧
    ∃ Cc : ℝ, 0 < Cc ∧ ∃ k : ℕ,
      ∀ (n d : ℕ) (C : CollSetting n d), C.Admissible → C.p = p → ∀ nc : ℕ, 1 ≤ nc →
        C.t0 * C.K * nc * C.p ≤ 1 →
        ∃ (na : ℕ) (c : GCirc (ExReg C nc ⊕ (ExReg C nc ⊕ Fin na)) (fun _ => 2)),
          (c.gateCount : ℝ) ≤ Cc * (2 + nc + C.t0 + C.K + Real.log (2 / C.δ)) ^ k ∧
          (na : ℝ) ≤ Cc * (2 + nc + C.t0 + C.K + Real.log (2 / C.δ)) ^ k ∧
          ∀ a : C.Cfg, C.InB nc a →
            ∀ y : RCfg (fun _ : ExReg C nc ⊕ (ExReg C nc ⊕ Fin na) => 2),
              (∀ i, y (.inr (.inr i)) = 0) →
              c.unitary y (fun r => match r with
                | .inl q => exEnc C nc a q
                | .inr _ => 0) =
                ∑ b : C.Cfg,
                  if C.InB nc b ∧ (∀ q, y (.inl q) = exEnc C nc a q) ∧
                      (∀ q, y (.inr (.inl q)) = exEnc C nc b q) then
                    (((8 : ℝ) ^ p) ^ (-(1 / 2 : ℝ)) * Real.sqrt (C.Gab a b) : ℝ)
                  else 0 := by sorry

end LatticeLindbladSim
