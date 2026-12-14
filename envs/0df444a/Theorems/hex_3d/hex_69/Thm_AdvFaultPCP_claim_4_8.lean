-- Prove2me | Theorems.hex_3d.hex_69.Thm_AdvFaultPCP_claim_4_8
-- name    : AdvFaultPCP.claim_4_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:46.847803+00:00
-- url     : https://prove2.me/theorems/3d69e93a-556e-5dc1-a840-b6077ebdda4e
-- title:
--   Claim 4.8: products of systematic tensor-power encodings are systematic encodings of the product in (C_0^{*2})^{⊗I}
-- statement:
--   Let $C_0\subseteq\mathbb F_q^n$ be a linear code with an encoding map $\mathrm{Enc}_0:\mathbb F_q^{K'_0}\simeq C_0$ systematic on $K'_0\subseteq[n]$, and $\mathrm{Enc}'_0:\mathbb F_q^{K'_0\sqcup K''_0}\simeq C_0^{*2}$ an encoding map of $C_0^{*2}=C_0*C_0$ systematic on $K'_0\sqcup K''_0\subseteq[n]$. For every $I\subseteq[u]$ and $x_1,x_2\in\mathbb F_q^{K_0'^I}$ there is $x'\in\mathbb F_q^{(K'_0\sqcup K''_0)^I\setminus K_0'^I}$ with $\mathrm{Enc}_0^{\otimes I}(x_1)*\mathrm{Enc}_0^{\otimes I}(x_2)=\mathrm{Enc}_0'^{\otimes I}(x_1*x_2,x')$.
--
--   Differences from the source:
--   - generalization: C_0 = RS(q, k′, E) with the systematic encodings of Section 4.2 → any linear code C_0 with an encoding systematic on K′_0 and an encoding of C_0^{*2} systematic on K′_0 ⊔ K″_0; reason: the claim and its proof use only these properties; it specializes to the Reed–Solomon C_0
--   - encoding: (x₁ * x₂, x′) on (K′_0 ⊔ K″_0)^I → m ↦ (x₁ x₂)(m) if every m_i ∈ K′_0, else x′(m); reason: same message
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Claim 4.8 (Section 4.2), p. 42

import Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes

set_option autoImplicit false

namespace AdvFaultPCP

/-- Claim 4.8 (Section 4.2; arXiv:2608.16860v1, p. 42). Let `C_0 ⊆ F_q^n` be a linear code with an
encoding map `Enc_0 : F_q^{K'_0} ≃ C_0` systematic on `K'_0 ⊆ [n]`, and let
`Enc'_0 : F_q^{K'_0 ⊔ K''_0} ≃ C_0^{*2}` be an encoding map of `C_0^{*2} = C_0 * C_0` systematic on
`K'_0 ⊔ K''_0 ⊆ [n]`. For every `I ⊆ [u]` and `x₁, x₂ ∈ F_q^{K'_0{}^I}` there is
`x' ∈ F_q^{(K'_0 ⊔ K''_0)^I ∖ K'_0{}^I}` with
`Enc_0^{⊗I}(x₁) * Enc_0^{⊗I}(x₂) = Enc'_0{}^{⊗I}(x₁ * x₂, x')` (Equation (28)). This is stated for
every such `C_0` (Section 4.2 takes the Reed–Solomon code `C_0 = RS(q, k', E)`). -/
theorem claim_4_8 {F : Type} [Field F] [Fintype F] (n : ℕ) (C0 : Submodule F (Fin n → F))
    (K0' K0'' : Finset (Fin n)) (hdisj : Disjoint K0' K0'')
    (Enc0 : (↥K0' → F) ≃ₗ[F] C0) (hsys : IsSystematicOn (fun x => (Enc0 x : Fin n → F)) Subtype.val)
    (Enc0' : (↥(K0' ∪ K0'') → F) ≃ₗ[F] schurSpan C0 C0)
    (hsys' : IsSystematicOn (fun x => (Enc0' x : Fin n → F)) Subtype.val)
    (u : ℕ) (I : Finset (Fin u)) (x1 x2 : (↥I → ↥K0') → F) :
    ∃ x' : {m : ↥I → ↥(K0' ∪ K0'') // ¬ ∀ i, (m i : Fin n) ∈ K0'} → F,
      tensorEncGen (fun _ : ↥I => ↥K0') (fun _ => Fin n) (fun _ x => (Enc0 x : Fin n → F)) x1 *
        tensorEncGen (fun _ : ↥I => ↥K0') (fun _ => Fin n) (fun _ x => (Enc0 x : Fin n → F)) x2 =
      tensorEncGen (fun _ : ↥I => ↥(K0' ∪ K0'')) (fun _ => Fin n)
        (fun _ x => (Enc0' x : Fin n → F))
        (fun m => if h : ∀ i, (m i : Fin n) ∈ K0' then (x1 * x2) (fun i => ⟨m i, h i⟩)
          else x' ⟨m, h⟩) := by sorry

end AdvFaultPCP
