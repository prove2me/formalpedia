-- Prove2me | Theorems.hex_32.hex_90.Thm_YardMAC_Degradable_section_9_2_two_degradable
-- name    : YardMAC.Degradable.section_9_2_two_degradable
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:45.028574+00:00
-- url     : https://prove2.me/theorems/329001c9-47d1-574b-a32e-f607df5b32f5
-- title:
--   Section 9.2 — two degradable channels: $I_c(A\rangle C_1C_2)\le I_c(A_1\rangle C_1)+I_c(A_2\rangle C_2)$
-- statement:
--   Let $\mathcal N_1:A'_1\to C_1$ and $\mathcal N_2:A'_2\to C_2$ be degradable channels between finite-dimensional systems, with isometric extensions $U_i:A'_i\to C_iE_i$, each degradable for the complement $\mathcal N_i^c=\operatorname{Tr}_{C_i}U_i(\cdot)U_i^\dagger$ of its own extension. Let $|\Psi\rangle_{AA'_1A'_2}$ be any pure input, with $A$ a reference system of arbitrary finite dimension, and $|\Omega\rangle_{AC_1C_2E_1E_2}=(U_1\otimes U_2)|\Psi\rangle$. Then
--   $$I_c(A\rangle C_1C_2)_\Omega\le I_c(A_1\rangle C_1)_{\omega_1}+I_c(A_2\rangle C_2)_{\omega_2},$$
--   where $\omega_1^{A_1C_1}=\mathcal N_1(\Psi)$ with $A_1\equiv AA'_2$, and $\omega_2^{A_2C_2}=\mathcal N_2(\Psi)$ with $A_2\equiv AA'_1$. Here $I_c(X\rangle Y)=H(Y)-H(XY)$ in bits; the left side is evaluated on $\Omega_{AC_1C_2}=(\mathrm{id}_A\otimes\mathcal N_1\otimes\mathcal N_2)(\Psi)$.
--
--   Differences from the source:
--   - encoding: C², E², A′², Ω_{AC²E²} = U1 ⊗ U2(Ψ_{AA′²}) → C1C2, E1E2, A′1A′2: Ω's AC1C2 marginal idTensorSuperop (isoChannel (tensorIso U₁ U₂)) (pureState Ψ) on A × (C₁ × C₂); reason: the source's superscript 2 abbreviates the pair of systems 1, 2; Tr_{E1E2} of (U1 ⊗ U2)Ψ is (id ⊗ N1 ⊗ N2)(Ψ)
--   - encoding: a channel N : A′ → C with a fixed isometric extension U : A′ → CE, N = Tr_E U(·)U†, N^c = Tr_C U(·)U† → an isometry U : Matrix (C × E) A′ ℂ (Uᴴ U = 1) with N = isoChannel U and N^c = isoComplement U; reason: every channel has an isometric extension (pp. 31–34), so quantifying over isometries U quantifies over all channels together with the extension the source fixes
--   - encoding: N degradable: N^c = N^d ∘ N for some channel N^d : C → E, N^c = Tr_C U → IsDegradable U: ∃ D with IsChannel D (a finite normalized Kraus family, i.e. CPTP) and isoComplement U X = D (isoChannel U X) for every operator X; reason: the source takes N^c for the same extension U that produces Ω (p. 125); equality on all operators is equality of linear maps
--   - encoding: A1 ≡ AA′2, A2 ≡ AA′1 → ω₁ on (A × A′₂) × C₁ and ω₂ on (A × A′₁) × C₂, obtained by regrouping Ψ's coordinates before applying id ⊗ Nᵢ; reason: relabelling of tensor factors
-- source:
--   arXiv:quant-ph/0506050v1, Section 9.2 (two degradable channels), p. 125

import Mathlib
import Definitions.hex_33.hex_84.Def_YardMAC_Degradable_Channels

noncomputable section

namespace YardMAC.Degradable

open QAlgorithms

/-- §9.2 (two degradable channels), p. 125 (PDF 134). Let `N₁ : A′₁ → C₁` and `N₂ : A′₂ → C₂` be
degradable channels with isometric extensions `Uᵢ : A′ᵢ → CᵢEᵢ` (each degradable for the
complement of its own `Uᵢ`). For every pure input `|Ψ⟩` on `A A′₁ A′₂`, with
`Ω = (U₁ ⊗ U₂) Ψ`:
`I_c(A⟩C₁C₂)_Ω ≤ I_c(A₁⟩C₁)_{ω₁} + I_c(A₂⟩C₂)_{ω₂}`, where `ω₁ = N₁(Ψ)` on `A₁C₁`, `A₁ ≡ AA′₂`,
and `ω₂ = N₂(Ψ)` on `A₂C₂`, `A₂ ≡ AA′₁`. Entropies in bits. -/
theorem section_9_2_two_degradable
    {A A₁ A₂ C₁ C₂ E₁ E₂ : Type*} [Fintype A] [DecidableEq A] [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (U₁ : Matrix (C₁ × E₁) A₁ ℂ) (U₂ : Matrix (C₂ × E₂) A₂ ℂ)
    (hU₁ : IsIsometry U₁) (hU₂ : IsIsometry U₂) (hdeg₁ : IsDegradable U₁)
    (hdeg₂ : IsDegradable U₂) (Ψ : A × (A₁ × A₂) → ℂ) (hΨ : IsUnitVector Ψ) :
    coherentInfo (idTensorSuperop (isoChannel (tensorIso U₁ U₂)) (pureState Ψ)) ≤
      coherentInfo (idTensorSuperop (isoChannel U₁)
          (pureState (fun x : (A × A₂) × A₁ => Ψ (x.1.1, (x.2, x.1.2))))) +
        coherentInfo (idTensorSuperop (isoChannel U₂)
          (pureState (fun x : (A × A₁) × A₂ => Ψ (x.1.1, (x.1.2, x.2))))) := by sorry

end YardMAC.Degradable
