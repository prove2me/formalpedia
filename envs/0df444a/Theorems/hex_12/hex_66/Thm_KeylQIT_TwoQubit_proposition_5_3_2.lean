-- Prove2me | Theorems.hex_12.hex_66.Thm_KeylQIT_TwoQubit_proposition_5_3_2
-- name    : KeylQIT.TwoQubit.proposition_5_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:09.659078+00:00
-- url     : https://prove2.me/theorems/1266a037-a71f-5f83-bd2a-28dfcf2b60c2
-- title:
--   Proposition 5.3.2 — $E_F$ of an isotropic state is the convex hull of $\varepsilon_{U\bar U}$ (corrected: (5.43) conditions read $\mathrm{tr}(\rho\widetilde F)\ge1$ / $<1$)
-- statement:
--   Let $H$ be a Hilbert space of arbitrary finite dimension $d$. For every isotropic state $\rho$ on $H\otimes H$ (a state with $[U\otimes\bar U,\rho]=0$ for all unitaries $U$), the entanglement of formation is the convex hull of $\varepsilon_{U\bar U}$: $E_F(\rho)=\inf\{\sum_j\lambda_j\varepsilon_{U\bar U}(\sigma_j)\mid\rho=\sum_j\lambda_j\sigma_j,\ \lambda_j\ge0,\ \sum_j\lambda_j=1,\ \sigma_j\text{ isotropic states}\}$ (Eq. (5.45)), where $\varepsilon_{U\bar U}(\sigma)=H(\gamma)+(1-\gamma)\log_2(d-1)$ if $\mathrm{tr}(\sigma\widetilde F)\ge1$ and $\varepsilon_{U\bar U}(\sigma)=0$ if $\mathrm{tr}(\sigma\widetilde F)<1$, with $\gamma=\frac1{d^2}\big(\sqrt{\mathrm{tr}(\sigma\widetilde F)}+\sqrt{(d-1)(d-\mathrm{tr}(\sigma\widetilde F))}\big)^2$ (Eqs. (5.43), (5.44)) and $H$ the binary entropy in bits.
--
--   Differences from the source:
--   - correction: ε_{UŪ}(ρ) = H(γ) + (1 − γ) log₂(d − 1) for tr(ρF̃) ≥ 1/d and 0 for tr(ρF̃) < 0 (5.43) → isoEpsilon: H(γ) + (1 − γ) log₂(d − 1) for tr(ρF̃) ≥ 1, 0 for tr(ρF̃) < 1; reason: the printed conditions leave tr(ρF̃) ∈ [0, 1/d) undefined (isotropic states have tr(ρF̃) ∈ [0, d], (3.16)); isotropic states are separable iff tr(ρF̃) ≤ 1 ((3.20) with (3.16)); Figure 5.3 plots ε from tr(ρF̃) = 1, where γ = 1 and the formula is 0; in fidelity terms f = tr(ρF̃)/d the cited source [150] (Terhal–Vollbrecht) has the threshold f ≥ 1/d, i.e. tr(ρF̃) ≥ 1. On [1/d, 1) the printed formula is positive (e.g. d = 2, t = 1/2: γ = (√½ + √(3/2))²/4 ≈ 0.93, ε ≈ 0.35 > 0) although those states are separable (E_F = 0), and on [0, 1/d) ε is undefined, so (5.45) is not well defined as printed
--   - encoding: states on finite dimensional Hilbert spaces H ⊗ K (H = ℂ², resp. ℂ^d) → complex matrices indexed by finite types (Fin 2 × Fin 2, resp. ι × ι with d = card ι); a state is QAlgorithms.IsDensityMatrix (PSD, trace 1); vectors are EuclideanSpace elements; reason: finite dimension; same instances
--   - reading: E_vN(ψ) = −tr(tr_H ρ ln tr_H ρ) printed with the natural logarithm in (5.3), p. 62 → E_vN in bits (−tr σ log₂ σ, σ = tr_H |ψ⟩⟨ψ|); reason: the book is inconsistent: (5.14)–(5.16), (5.24), (5.28), (5.39), (5.43) and Figures 5.1–5.3 use log₂ (E_F = 1 for a Bell state; E_F(ψ) = H(…) with H in bits in (5.15)); the stated formulas hold only in base 2
--   - encoding: E_F(ρ) = inf over decompositions ρ = Σ_j p_j |ψ_j⟩⟨ψ_j| into a convex sum of pure states (5.13) → real sInf of {Σ_j p_j E_vN(ψ_j)} over finite families (p_j ≥ 0, Σ p_j = 1, ‖ψ_j‖ = 1, ρ = Σ_j p_j |ψ_j⟩⟨ψ_j|); reason: for a density matrix the set is nonempty (spectral decomposition) and bounded below by 0, so the real infimum is the book's; attainment is not assumed
--   - encoding: isotropic state / P_{UŪ}σ = σ (pp. 26–27, (5.45)) → IsIsotropicState σ: IsDensityMatrix σ ∧ ∀ U ∈ unitaryGroup, (U ⊗ Ū)σ = σ(U ⊗ Ū); reason: p. 27: the fixed points of the twirl P_{UŪ} are exactly the U ⊗ Ū-invariant (isotropic) states
--   - encoding: inf{Σ_j λ_j ε_{UŪ}(σ_j) | ρ = Σ_j λ_j σ_j, P_{UŪ}σ = σ} (5.45), with 0 ≤ λ_j ≤ 1, Σ λ_j = 1 as in (5.35) → sInf (isoHullValues ρ): finite families with w_j ≥ 0, Σ w_j = 1, σ_j isotropic states, ρ = Σ_j w_j σ_j; reason: the set is nonempty (ρ = 1·ρ) and bounded below by 0 (ε ≥ 0 since γ ∈ [0, 1]), so the real infimum is the book's
--   - encoding: tr(Fρ) (resp. tr(ρF̃)), a real number → real part of the trace; reason: F, F̃ and ρ are hermitian, so the trace is real
--   - encoding: binary entropy H(x) = −x log₂ x − (1 − x) log₂(1 − x) (5.16) → QAlgorithms.binEntropy2 x = Real.binEntropy x / Real.log 2 (0 log 0 = 0); reason: same function on [0, 1], where every argument in these statements lies
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Proposition 5.3.2, p. 73

import Definitions.hex_f8.hex_8b.Def_KeylQIT_TwoQubit_Measures
import Definitions.hex_8f.hex_8f.Def_KeylQIT_TwoQubit_Symmetric

open scoped Matrix ComplexOrder

namespace KeylQIT.TwoQubit

/-- **Proposition 5.3.2** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Proposition 5.3.2, p. 73), with the case conditions of (5.43)
corrected. Let `H = ℂ^d` be of arbitrary finite dimension (`d = Fintype.card ι`). For any isotropic
state `ρ` on `H ⊗ H` (`[U ⊗ Ū, ρ] = 0` for all unitaries `U`) the entanglement of formation is the
convex hull of `ε_{UŪ}`:
`E_F(ρ) = inf{Σ_j λ_j ε_{UŪ}(σ_j) | ρ = Σ_j λ_j σ_j, λ_j ≥ 0, Σ_j λ_j = 1, σ_j isotropic}`,
Eq. (5.45), where `ε_{UŪ}(σ) = H(γ) + (1 − γ) log₂(d − 1)` if `tr(σF̃) ≥ 1` and `0` if
`tr(σF̃) < 1`, `γ = (1/d²)(√tr(σF̃) + √((d − 1)(d − tr(σF̃))))²` (Eqs. (5.43), (5.44); printed
conditions `≥ 1/d` / `< 0`). -/
theorem proposition_5_3_2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix (ι × ι) (ι × ι) ℂ) (hρ : IsIsotropicState ρ) :
    entanglementOfFormation ρ = sInf (isoHullValues ρ) := by sorry

end KeylQIT.TwoQubit
