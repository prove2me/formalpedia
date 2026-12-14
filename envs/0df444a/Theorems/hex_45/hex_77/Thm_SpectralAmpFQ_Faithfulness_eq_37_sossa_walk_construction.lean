-- Prove2me | Theorems.hex_45.hex_77.Thm_SpectralAmpFQ_Faithfulness_eq_37_sossa_walk_construction
-- name    : SpectralAmpFQ.Faithfulness.eq_37_sossa_walk_construction
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-14T22:19:11.623811+00:00
-- url     : https://prove2.me/theorems/4577b199-10d1-5271-8a65-1131e598a097
-- title:
--   Eq. (37) as a construction: the qubitization block of Eqs. (59)-(61) built from block encodings of the SOSSA terms encodes $2(H+\beta I)/\lambda_{\mathrm{SOS}}-I$, walk eigenphases (2)
-- statement:
--   **(A) Generic qubitization step (Eqs. (59)-(61), (2)).** Let $\iota$, $K$, $S$ and $S'_\alpha$ be finite index sets. For each term $\alpha\in\iota$ let $O_\alpha:\mathbb C^S\to\mathbb C^{S'_\alpha}$, $\lambda_\alpha>0$, and let $U_\alpha$ be a unitary on $\mathbb C^K$. Let $\iota_{\mathrm{in}}:\mathbb C^S\to\mathbb C^K$ be an isometry common to all terms and $\iota_{\mathrm{out},\alpha}$ an isometry for each term, with $\iota_{\mathrm{out},\alpha}^\dagger U_\alpha\iota_{\mathrm{in}}=O_\alpha/\lambda_\alpha$ (Eq. (59)). Let $\Lambda=\sum_\alpha\lambda_\alpha^2$, and let $\mathrm{PREP}$ be a unitary on $\mathbb C^\iota$ with $\mathrm{PREP}|a_0\rangle=\sum_\alpha(\lambda_\alpha/\sqrt\Lambda)|\alpha\rangle$. Put
--   $$\mathrm{Be}=(\mathrm{PREP}^\dagger\otimes I)\Big(\sum_\alpha|\alpha\rangle\langle\alpha|\otimes U_\alpha^\dagger(2\iota_{\mathrm{out},\alpha}\iota_{\mathrm{out},\alpha}^\dagger-I)U_\alpha\Big)(\mathrm{PREP}\otimes I)\quad(60),$$
--   $W=(2\Pi_{\mathrm{all}}-I)\mathrm{Be}$ (61), where $\Pi_{\mathrm{all}}$ projects onto the range of $|a_0\rangle\otimes\iota_{\mathrm{in}}$, and $Q=\sum_\alpha O_\alpha^\dagger O_\alpha$. Then:
--   - $\mathrm{Be}$ is unitary and Hermitian, and $(|a_0\rangle\otimes\iota_{\mathrm{in}})^\dagger\,\mathrm{Be}\,(|a_0\rangle\otimes\iota_{\mathrm{in}})=2Q/\Lambda-I$;
--   - $W$ is unitary;
--   - for every eigenvector $\psi\ne0$ of $Q$ with eigenvalue $\mu$: $0\le\mu\le\Lambda$, and for each sign $s=\pm1$ some nonzero $v\in\operatorname{span}\{|a_0\rangle\iota_{\mathrm{in}}\psi,\ \mathrm{Be}|a_0\rangle\iota_{\mathrm{in}}\psi\}$ has $Wv=e^{is\phi}v$, $\phi=\arccos(2\mu/\Lambda-1)$.
--
--   **(B1) The LCU of Eq. (63).** Let $N^{1/3}=2^{n_p}-1$ with $n_p\ge1$ and $\Omega>0$. For every electron $j$ and direction $w$,
--   $$T_{j,w}=\tfrac12\sum_{b\in\{0,1\}}\sum_{r=0}^{n_p-2}\frac{\sqrt2\pi}{\Omega^{1/3}}2^r\sum_{p\in G}(-1)^{b(1+p_{w,r})}|p\rangle\langle p|_j ,$$
--   where $p_{w,r}$ is the $r$-th bit of $|p_w|$. Each $\sum_p(-1)^{b(1+p_{w,r})}|p\rangle\langle p|_j$ is unitary, and the coefficients sum to $\lambda_{T_{j,w}}$ (34).
--
--   **(B2) The SOSSA instance.** Let $\eta\ge1$, $n_p\ge2$, $\Omega>0$ and $\zeta_\ell\ge0$. Take the terms $O_\alpha\in\{T_{j,w},\ \sqrt{C_\nu}\tilde V_\nu,\ \sqrt{C_\nu}\tilde X_{j,\nu}\}$ with $\lambda_\alpha\in\{\lambda_{T_{j,w}},\ \sqrt{C_\nu}(\eta+Z_{\mathrm{tot}}),\ \sqrt{C_\nu}\}$ (Eqs. (34)-(36)). Then:
--   - every $\lambda_\alpha>0$, $\sum_\alpha\lambda_\alpha^2=\lambda_{\mathrm{SOS}}$ (38), and $\sum_\alpha O_\alpha^\dagger O_\alpha=H+\beta I$ (26);
--   - block encodings of all $O_\alpha$ with these normalizations exist on a common ancilla space, and a $\mathrm{PREP}$ with $\mathrm{PREP}|a_0\rangle=\sum_\alpha(\lambda_\alpha/\sqrt{\lambda_{\mathrm{SOS}}})|\alpha\rangle$ exists for every $a_0$;
--   - for **every** such choice, the construction of (A) satisfies $(|a_0\rangle\otimes\iota_{\mathrm{in}})^\dagger\mathrm{Be}(|a_0\rangle\otimes\iota_{\mathrm{in}})=2(H+\beta I)/\lambda_{\mathrm{SOS}}-I$ (37);
--   - for every eigenvalue $E_k$ of $H$ with eigenvector $\psi$ and each $s=\pm1$, some nonzero $v\in\operatorname{span}\{|a_0\rangle\iota_{\mathrm{in}}\psi,\mathrm{Be}|a_0\rangle\iota_{\mathrm{in}}\psi\}$ has $Wv=e^{is\phi_k}v$, where $\phi_k=\arccos(2(E_k+\beta)/\lambda_{\mathrm{SOS}}-1)$ (2).
--
--   Precision, Toffoli costs and the end-to-end cost are not part of this statement (see the mission description).
--
--   Differences from the source:
--   - generalization: Π_l, Π_m orthogonal projectors onto the ancilla zero strings |0⟩_l, |0⟩_m (59) → arbitrary isometries ι_in (common to all terms) and ι_out,α (per term) into a finite space K; reason: the zero-string embeddings |0⟩ ⊗ I are isometries, so the source's block encodings are a special case
--   - generalization: the construction (60)-(61) for the SOS decomposition of Eq. (1) → part (A) for any finite family of (possibly rectangular) terms O_α with block encodings, instantiated in part (B) for the SOSSA terms of Eq. (26); reason: the paper presents (59)-(61) for a generic SOS decomposition; (B) is the specialization
--   - reading: PREP prepares an appropriately weighted superposition over |α⟩ (p. 9) → PREP unitary with PREP|a₀⟩ = Σ_α (λ_α/√λ_SOS)|α⟩, λ_SOS = Σ_α λ_α²; reason: these weights make (60) a block encoding of 2H†_SOSSA H_SOSSA/λ_SOS − 1, i.e. of H_SOSSA/√λ_SOS (p. 3)
--   - reading: a block encoding of 2(H + βI)/λ_SOS − I (37), 'not accounting for minor success probability adjustments due to compilation choices' (p. 6) → the exact identity (|a₀⟩ ⊗ ι_in)† Be (|a₀⟩ ⊗ ι_in) = (2/λ_SOS)(H + βI) − I for every choice of per-term block encodings and PREP, together with the existence of such choices; reason: the paper states no precision for (37); the compiled circuit's precision and Toffoli costs (Tables I, III, IV; App. B) are outside this item (SUPPLEMENT.md)
--   - reading: the walk operator has eigenphases given in Eq. (2) (p. 9) → for every eigenpair (E, ψ) of H and s = ±1, some nonzero v in span{|a₀⟩ι_in ψ, Be|a₀⟩ι_in ψ} has W v = e^{i s ϕ} v with ϕ = arccos(2(E + β)/λ_SOS − 1); also Be and W unitary, Be Hermitian; reason: qubitization reading of 'eigenphases'; for 2(E + β)/λ_SOS − 1 = ±1 the invariant subspace is one-dimensional, so eigenvector existence is stated instead of a basis
--   - reading: λ_{Ṽ_ν} = η + Z_tot (35), λ_{X̃_{j,ν}} = 1 (36), weighted by C_ν in (38) → the generators V_ν = √C_ν Ṽ_ν and X_{j,ν} = √C_ν X̃_{j,ν} of (65), (68) with normalizations √C_ν(η + Z_tot) and √C_ν; reason: the same SOS terms and the same λ_SOS: C_ν Ṽ†Ṽ = V_ν†V_ν and C_ν λ²_{Ṽ_ν} = (√C_ν λ_{Ṽ_ν})²
--   - reading: the rectangular block encoding of each term leads to normalization factors (34)-(36), via the LCU (63) → (63) as an exact matrix identity with unitary terms and coefficient sum λ_{T_{j,w}}, and the existence of block encodings of every generator with normalizations (34)-(36) on a common ancilla space; reason: the paper's circuit-level compilation (Appendix B) is not formalized; what (34)-(36) assert is the existence of block encodings with these normalizations
--   - encoding: every η and n_p (N^{1/3} = 2^{n_p} − 1) → hypotheses η ≥ 1 and n_p ≥ 2 in part (B2); (63) is stated for every n_p ≥ 1; reason: for n_p = 1 (T_{j,w} = 0, λ_{T_{j,w}} = 0) or η = 0 some λ_α vanishes and O_α/λ_α is undefined; only these cases are excluded
--   - generalization: positive integer charges ζ_ℓ (the repetition trick (67)-(74)) → real charges ζ_ℓ ≥ 0; reason: the normalization η + Z_tot holds for any nonnegative charges; integer charges are a special case
-- source:
--   arXiv:2607.15358v1, Eq. (37) (block encoding of 2(H+βI)/λSOS − I), p. 6 (with Eq. (2), p. 3; Eqs. (34)-(36), (38), p. 6; Eqs. (59)-(61), p. 9; Eqs. (63)-(68), p. 10)

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms
import Definitions.hex_6c.hex_b9.Def_SpectralAmpFQ_Faithfulness_Qubitization
import Definitions.hex_1f.hex_ce.Def_SpectralAmpFQ_Faithfulness_SOSSAWalk

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace SpectralAmpFQ.Faithfulness

open SpectralAmpFQ

/-- SOSSA walk construction: Eq. (37) as a construction (arXiv:2607.15358v1, Eq. (37), p. 6, with
Eqs. (2), p. 3; (34)-(36), (38), p. 6; (59)-(61), p. 9; (63)-(68), p. 10).

(A) Generic qubitization step (Eqs. (59)-(61), (2)). Let each term `α` have a block encoding
`ιout,α† U_α ιin = O_α/λ_α` (Eq. (59); `ιin` common to all terms, `ιout,α` per term, `λ_α > 0`),
and let `PREP` be a unitary on the `α` register with `PREP|a0⟩ = Σ_α (λ_α/√Λ)|α⟩`, `Λ = Σ_α λ_α²`.
Then `Be = (PREP† ⊗ I)(Σ_α |α⟩⟨α| ⊗ U_α†(2 ιout,α ιout,α† - I)U_α)(PREP ⊗ I)` (Eq. (60)) is
unitary and Hermitian, its compression to `|a0⟩ ⊗ ιin` is `2(Σ_α O_α†O_α)/Λ - I`, the walk
`W = (2Π_all - I)Be` (Eq. (61)) is unitary, and for every eigenvector `ψ` of `Q = Σ_α O_α†O_α`
with eigenvalue `μ`: `0 ≤ μ ≤ Λ`, and `e^{±iϕ}`, `ϕ = arccos(2μ/Λ - 1)`, are eigenvalues of `W`
with eigenvectors in `span{|a0⟩ιin ψ, Be|a0⟩ιin ψ}`.

(B) The SOSSA instance. (B1) For `N^{1/3} = 2^{n_p} - 1` (`n_p ≥ 1`) and `Ω > 0`, Eq. (63) holds
exactly: `T_{j,w} = ½ Σ_{b ∈ {0,1}} Σ_{r=0}^{n_p-2} (√2π/Ω^{1/3}) 2^r Σ_p (-1)^{b(1+p_{w,r})}
|p⟩⟨p|_j`, each `Σ_p (-1)^{b(1+p_{w,r})}|p⟩⟨p|_j` is unitary, and the LCU coefficients sum to
`λ_{T_{j,w}}` (Eq. (34)). (B2) For `η ≥ 1`, `n_p ≥ 2`, `Ω > 0` and nonnegative charges: the
normalizations `λ_α` of Eqs. (34)-(36) (`λ_{T_{j,w}}`, `√C_ν (η + Z_tot)`, `√C_ν`) are positive,
`Σ_α λ_α² = λ_SOS` (Eq. (38)), `Σ_α O_α†O_α = H + βI` (Eq. (26)), the generators
`T_{j,w}, √C_ν Ṽ_ν, √C_ν X̃_{j,ν}` have block encodings with these normalizations on a common
ancilla space, a `PREP` with column `λ_α/√λ_SOS` exists, and for every such choice the
construction of (A) block-encodes `2(H + βI)/λ_SOS - I` (Eq. (37)) and its walk has the
eigenvalues `e^{±iϕ_k}`, `ϕ_k = arccos(2(E_k + β)/λ_SOS - 1)` (Eq. (2)), for every eigenvalue
`E_k` of `H`. -/
theorem eq_37_sossa_walk_construction :
    (∀ (ι K S : Type) [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Fintype S]
      [DecidableEq S] (S' : ι → Type) [∀ α, Fintype (S' α)] [∀ α, DecidableEq (S' α)]
      (O : (α : ι) → Matrix (S' α) S ℂ) (lam : ι → ℝ) (U : ι → Matrix K K ℂ)
      (ιin : Matrix K S ℂ) (ιout : (α : ι) → Matrix K (S' α) ℂ) (PREP : Matrix ι ι ℂ) (a0 : ι),
      (∀ α, IsRectBlockEncoding (U α) ιin (ιout α) (lam α) (O α)) →
      PREP ∈ Matrix.unitaryGroup ι ℂ →
      (∀ α, PREP α a0 = ((lam α / Real.sqrt (∑ β, lam β ^ 2) : ℝ) : ℂ)) →
      let Λ : ℝ := ∑ α, lam α ^ 2
      let Q : Matrix S S ℂ := ∑ α, (O α)ᴴ * O α
      let Be : Matrix (ι × K) (ι × K) ℂ := beOp PREP (fun α => reflTerm (U α) (ιout α))
      let W : Matrix (ι × K) (ι × K) ℂ := walkOp a0 ιin Be
      Be ∈ Matrix.unitaryGroup (ι × K) ℂ ∧ Beᴴ = Be ∧
      (inEmb a0 ιin)ᴴ * Be * inEmb a0 ιin = ((2 / Λ : ℝ) : ℂ) • Q - 1 ∧
      W ∈ Matrix.unitaryGroup (ι × K) ℂ ∧
      ∀ (μ : ℝ) (ψ : S → ℂ), ψ ≠ 0 → Q.mulVec ψ = (μ : ℂ) • ψ →
        0 ≤ μ ∧ μ ≤ Λ ∧
        ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ v : ι × K → ℂ, v ≠ 0 ∧
          v ∈ Submodule.span ℂ
            {(inEmb a0 ιin).mulVec ψ, Be.mulVec ((inEmb a0 ιin).mulVec ψ)} ∧
          W.mulVec v = Complex.exp ((s * Real.arccos (2 * μ / Λ - 1) : ℝ) * Complex.I) • v) ∧
    (∀ (η np : ℕ) (Ω : ℝ), 1 ≤ np → 0 < Ω →
      (∀ (j : Fin η) (w : Fin 3), Tjw η (npGrid np) Ω j w =
        ∑ b : Fin 2, ∑ r ∈ Finset.range (np - 1),
          ((lcuCoeff Ω r : ℝ) : ℂ) • lcuSign η (npGrid np) j w b r) ∧
      (∀ (j : Fin η) (w : Fin 3) (b : Fin 2) (r : ℕ),
        lcuSign η (npGrid np) j w b r ∈ Matrix.unitaryGroup (Reg η (npGrid np)) ℂ) ∧
      ∑ _b : Fin 2, ∑ r ∈ Finset.range (np - 1), lcuCoeff Ω r = lamTjw np Ω) ∧
    (∀ (η np L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ),
      1 ≤ η → 2 ≤ np → 0 < Ω → (∀ ℓ, 0 ≤ ζ ℓ) →
      let n : ℕ := npGrid np
      let H : Matrix (Reg η n) (Reg η n) ℂ := Ham η n Ω ζ R
      let β : ℝ := shiftBeta η n Ω ζ R
      let Λ : ℝ := lamSOS η np Ω (∑ ℓ, ζ ℓ)
      (∀ α, 0 < sLam η np Ω (∑ ℓ, ζ ℓ) α) ∧
      ∑ α, sLam η np Ω (∑ ℓ, ζ ℓ) α ^ 2 = Λ ∧
      ∑ α, (sGen η n Ω ζ R α)ᴴ * sGen η n Ω ζ R α = H + (β : ℂ) • 1 ∧
      (∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (ιin : Matrix K (Reg η n) ℂ)
          (U : SIdx η n → Matrix K K ℂ) (ιout : (α : SIdx η n) → Matrix K (SOut η n α) ℂ),
        ∀ α, IsRectBlockEncoding (U α) ιin (ιout α) (sLam η np Ω (∑ ℓ, ζ ℓ) α)
          (sGen η n Ω ζ R α)) ∧
      (∀ a0 : SIdx η n, ∃ PREP : Matrix (SIdx η n) (SIdx η n) ℂ,
        PREP ∈ Matrix.unitaryGroup (SIdx η n) ℂ ∧
        ∀ α, PREP α a0 = ((sLam η np Ω (∑ ℓ, ζ ℓ) α / Real.sqrt Λ : ℝ) : ℂ)) ∧
      ∀ (K : Type) [Fintype K] [DecidableEq K] (ιin : Matrix K (Reg η n) ℂ)
        (U : SIdx η n → Matrix K K ℂ) (ιout : (α : SIdx η n) → Matrix K (SOut η n α) ℂ)
        (PREP : Matrix (SIdx η n) (SIdx η n) ℂ) (a0 : SIdx η n),
        (∀ α, IsRectBlockEncoding (U α) ιin (ιout α) (sLam η np Ω (∑ ℓ, ζ ℓ) α)
          (sGen η n Ω ζ R α)) →
        PREP ∈ Matrix.unitaryGroup (SIdx η n) ℂ →
        (∀ α, PREP α a0 = ((sLam η np Ω (∑ ℓ, ζ ℓ) α / Real.sqrt Λ : ℝ) : ℂ)) →
        let Be : Matrix (SIdx η n × K) (SIdx η n × K) ℂ :=
          beOp PREP (fun α => reflTerm (U α) (ιout α))
        (inEmb a0 ιin)ᴴ * Be * inEmb a0 ιin = ((2 / Λ : ℝ) : ℂ) • (H + (β : ℂ) • 1) - 1 ∧
        ∀ (E : ℝ) (ψ : Reg η n → ℂ), ψ ≠ 0 → H.mulVec ψ = (E : ℂ) • ψ →
          ∀ s : ℝ, (s = 1 ∨ s = -1) → ∃ v : SIdx η n × K → ℂ, v ≠ 0 ∧
            v ∈ Submodule.span ℂ
              {(inEmb a0 ιin).mulVec ψ, Be.mulVec ((inEmb a0 ιin).mulVec ψ)} ∧
            (walkOp a0 ιin Be).mulVec v =
              Complex.exp ((s * Real.arccos (2 * (E + β) / Λ - 1) : ℝ) * Complex.I) • v) := by sorry

end SpectralAmpFQ.Faithfulness
