-- Prove2me | Theorems.hex_38.hex_85.Thm_ModiDiscord_svd_nullity
-- name    : ModiDiscord.svd_nullity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:25.665631+00:00
-- url     : https://prove2.me/theorems/3885e7e8-d465-52d4-8eb2-5c93e8728adf
-- title:
--   Sec. IV.C.3 — singular-value nullity condition: $D(B|A)=0$ iff the $S_p$ with nonzero singular value commute; $\mathrm{rank}\,R>d_A$ excludes $C_A$ (corrected: only nonzero singular values)
-- statement:
--   Let $\{A_n\}$ ($d_A^2$ operators) and $\{B_m\}$ ($d_B^2$ operators) be bases of Hermitian operators of $A$ and $B$, and expand a finite-dimensional state as $\rho_{AB}=\sum_{nm}R_{nm}A_n\otimes B_m$ with the real matrix $R=\sum_pr_p\,u_pw_p^{\mathsf T}$ written through its singular-value decomposition over the nonzero singular values $r_p>0$ (orthonormal $u_p$, $w_p$; $p$ ranges over $\mathrm{rank}\,R$ indices). With $S_p=\sum_nu_{pn}A_n$ and $T_p=\sum_mw_{pm}B_m$: $\rho_{AB}=\sum_pr_pS_p\otimes T_p$; $D(B|A)=0$ iff the $S_p$ pairwise commute; and if $\mathrm{rank}\,R>d_A$ then $\rho_{AB}$ is not classical with respect to $A$.
--
--   Differences from the source:
--   - correction: 'D(B|A) = 0 if and only if the operators S_n commute' with R = Uᵀ r W over all singular values → the commutation condition only for the S_p with r_p > 0 (compact SVD); reason: with r_pp = 0 the S_p do not enter ρ and are arbitrary: for ρ = 1/4 on two qubits (D = 0) a full SVD may contain S_p ∝ σ_x and σ_z, which do not commute; the page itself counts rank(R)(rank(R) − 1)/2 relations
--   - encoding: R = Uᵀ r W with U, W orthogonal and r diagonal → R_nm = Σ_p r_p u_pn w_pm with orthonormal families u_p, w_p and r_p > 0; reason: the compact form of the same singular-value decomposition
--   - encoding: {A_n} a basis of Hermitian operators → d_A² Hermitian matrices indexed by A × A, linearly independent over ℂ (likewise for B); reason: a set of d² linearly independent Hermitian operators is a basis; same instances
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. IV.C.3 (singular-value nullity condition), p. 27

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Singular-value nullity condition** (Modi et al., arXiv:1112.6238v3, Sec. IV.C.3, p. 27). Let
`{A_n}` and `{B_m}` be bases of Hermitian operators of `A` and `B` (`d_A²`, `d_B²` linearly
independent Hermitian matrices), and expand `ρ_AB = Σ_{nm} R_nm A_n ⊗ B_m` with the real
correlation matrix `R = Σ_p r_p u_p w_pᵀ` given by its singular-value decomposition over the
nonzero singular values `r_p > 0` (orthonormal `u_p`, `w_p`; `p` ranges over `rank R` indices).
With `S_p = Σ_n u_{pn} A_n`, `T_p = Σ_m w_{pm} B_m`: `ρ_AB = Σ_p r_p S_p ⊗ T_p`; `D(B|A) = 0` iff
the `S_p` pairwise commute; and if `rank R > d_A` then `ρ_AB` is not classical with respect to
`A`. -/
theorem svd_nullity {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (Aop : A × A → Matrix A A ℂ) (Bop : B × B → Matrix B B ℂ)
    (hAh : ∀ n, (Aop n).IsHermitian) (hBh : ∀ m, (Bop m).IsHermitian)
    (hAi : LinearIndependent ℂ Aop) (hBi : LinearIndependent ℂ Bop)
    (k : ℕ) (u : Fin k → A × A → ℝ) (w : Fin k → B × B → ℝ) (r : Fin k → ℝ)
    (hu : ∀ p q, ∑ n, u p n * u q n = if p = q then 1 else 0)
    (hw : ∀ p q, ∑ m, w p m * w q m = if p = q then 1 else 0)
    (hr : ∀ p, 0 < r p)
    (hR : ρ = ∑ n, ∑ m, ((∑ p, r p * u p n * w p m : ℝ) : ℂ) • (Aop n ⊗ₖ Bop m)) :
    ρ = ∑ p, (r p : ℂ) • ((∑ n, (u p n : ℂ) • Aop n) ⊗ₖ (∑ m, (w p m : ℂ) • Bop m)) ∧
    (discord ρ = 0 ↔ ∀ p q : Fin k,
        Commute (∑ n, (u p n : ℂ) • Aop n) (∑ n, (u q n : ℂ) • Aop n)) ∧
    (Fintype.card A < k → ¬ NoLocalBroadcast.Broadcast.IsClassicalQuantum ρ) := by sorry

end ModiDiscord
