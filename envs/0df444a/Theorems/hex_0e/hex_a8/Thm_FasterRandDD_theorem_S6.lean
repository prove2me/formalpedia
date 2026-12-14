-- Prove2me | Theorems.hex_0e.hex_a8.Thm_FasterRandDD_theorem_S6
-- name    : FasterRandDD.theorem_S6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:32.378171+00:00
-- url     : https://prove2.me/theorems/0ea85348-0540-587c-a224-d555410384dc
-- title:
--   Theorem S6 (corrected: twirl condition for P ≠ I) — subsystem errors ≤ 2Σ‖E_P‖ (deterministic) and ≤ 2(Σ‖E_P‖)² (randomized)
-- statement:
--   Let the system be $n$ qubits and the bath finite-dimensional, and let $D$ be a unitary on $\mathcal H_S\otimes\mathcal H_B$ with Pauli expansion $D=\sum_{P\in\mathcal P}P\otimes E_P$: $\mathcal P$ is a set of Pauli strings containing $I$ and $E_P=2^{-n}\operatorname{tr}_S((P\otimes I)D)$ vanishes for $P\notin\mathcal P$. Put $s=\sum_{P\in\mathcal P\setminus\{I\}}\|E_P\|$ and assume $s\le1$. Let $G$ be a finite nonempty set of unitaries on $\mathcal H_S$ with $\sum_{g\in G}gPg^\dagger=0$ for every $P\in\mathcal P\setminus\{I\}$, and $\mathcal R(\rho)=|G|^{-1}\sum_{g\in G}(gDg^\dagger)\rho(gDg^\dagger)^\dagger$. Then for all density matrices $\rho_S,\rho_B$ and $\rho=\rho_S\otimes\rho_B$:
--   $$\tfrac12\|\operatorname{tr}_B(D\rho D^\dagger)-\rho_S\|_1\le2s\quad\text{(S134 = Eq. (13))},\qquad\tfrac12\|\operatorname{tr}_B\mathcal R(\rho)-\rho_S\|_1\le2s^2\quad\text{(S135 = Theorem 2)}.$$
--
--   Differences from the source:
--   - correction: ∀ P ∈ 𝒫: Σ_{g∈G} gPg† = 0 → the twirl condition for every P ∈ 𝒫∖{I} only; reason: for P = I the sum is |G|·I ≠ 0, so the printed hypothesis is never satisfiable (the theorem would be vacuous); the proof uses the condition only for P ≠ I (S145); no case of the intended theorem is excluded
--   - encoding: D = Σ_{P∈𝒫} P⊗E_P with 𝒫 'the set of required Pauli operators' → E_P := 2^{-n} tr_S((P⊗I)D), E_P = 0 for P ∉ 𝒫, I ∈ 𝒫; reason: the Pauli expansion is unique; adding I to 𝒫 changes neither s nor the twirl hypothesis
--   - generalization: G a decoupling group → any finite nonempty set of system unitaries; reason: the proof uses only unitarity of each g and the twirl condition; every decoupling group is such a set
--   - reading: ∀ ρ_S(0) (with ρ = ρ_S(0)⊗ρ_B, (S133)) → for all density matrices ρ_S and ρ_B; reason: the bath state of (S133) is arbitrary
--   - reading: an arbitrary bath (dimension not stated) and channels in the diamond/trace norm framework of Watrous [46] → finite-dimensional system and bath of arbitrary dimensions (finite index types); reason: the paper's channel framework (diamond and trace norms, partial trace) is finite-dimensional; planning decision recorded in BRIEF standing assumptions
--   - encoding: ½‖·‖₁ → half the published traceNorm (Re tr √(M†M)); reason: same norm
--   - generalization: D a deterministic DD propagator (Eq. (6); H_S = 0, (S133)) → any unitary D on H_S⊗H_B; reason: the hypotheses constrain D only through its Pauli expansion and the proof (S136)-(S147) uses only unitarity; every DD propagator is unitary
-- source:
--   C. Yi, L. Kim, M. Marvian, Faster Randomized Dynamical Decoupling, arXiv:2409.18369v2, Theorem S6, SM p. 15 (PDF p. 22)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_42.hex_c8.Def_FasterRandDD_Pauli
import Definitions.hex_af.hex_4f.Def_FasterRandDD_DD

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

/-!
Theorem S6 (Randomized DD error bound for the system Hilbert space; restatement of Theorem 2,
with Eq. (13)) — Yi, Kim, Marvian, *Faster Randomized Dynamical Decoupling*,
arXiv:2409.18369v2, SM p. 15, Eqs. (S134)–(S135) (PDF p. 22); main text p. 4, Eqs. (13)–(14).

`n` system qubits, a finite bath with basis `b`, a unitary `D` on `H_S ⊗ H_B` with Pauli expansion
`D = Σ_{P ∈ Ps} P ⊗ E_P` (`Ps` a set of Pauli strings containing `I`; `E_P = 2^{-n} tr_S((P ⊗ I)D)`
vanishes for `P ∉ Ps`), `s = Σ_{P ∈ Ps∖{I}} ‖E_P‖ ≤ 1`, a finite nonempty set `G` of system
unitaries with `Σ_{g ∈ G} g P g† = 0` for every `P ∈ Ps∖{I}`, and
`R(ρ) = |G|⁻¹ Σ_{g ∈ G} (gDg†) ρ (gDg†)†`. For all densities `ρ_S`, `ρ_B` and `ρ = ρ_S ⊗ ρ_B`:
`½‖tr_B(DρD†) - ρ_S‖₁ ≤ 2s` (S134) and `½‖tr_B R(ρ) - ρ_S‖₁ ≤ 2s²` (S135).
-/

namespace FasterRandDD

theorem theorem_S6 {n : ℕ} {b : Type} [Fintype b] [DecidableEq b]
    (D : Matrix (Qubits n × b) (Qubits n × b) ℂ)
    (hD : D ∈ Matrix.unitaryGroup (Qubits n × b) ℂ)
    (Ps : Finset (Fin n → Fin 4)) (hI : idString n ∈ Ps)
    (hout : ∀ a, a ∉ Ps → pauliCoeff D a = 0)
    (hs : ∑ a ∈ Ps.erase (idString n), ‖pauliCoeff D a‖ ≤ 1)
    (G : Finset (Matrix (Qubits n) (Qubits n) ℂ)) (hGne : G.Nonempty)
    (hGu : ∀ g ∈ G, g ∈ Matrix.unitaryGroup (Qubits n) ℂ)
    (htwirl : ∀ a ∈ Ps.erase (idString n), ∑ g ∈ G, g * pauliString a * gᴴ = 0)
    (ρS : Matrix (Qubits n) (Qubits n) ℂ) (hρS : IsDensity ρS)
    (ρB : Matrix b b ℂ) (hρB : IsDensity ρB) :
    let sE : ℝ := ∑ a ∈ Ps.erase (idString n), ‖pauliCoeff D a‖
    QAlgorithms.traceNorm (WildeQIT.partialTraceRight (D * (ρS ⊗ₖ ρB) * Dᴴ) - ρS) / 2 ≤
        2 * sE ∧
      QAlgorithms.traceNorm
          (WildeQIT.partialTraceRight
              (randChannel (fun g : G => (g : Matrix (Qubits n) (Qubits n) ℂ)) D (ρS ⊗ₖ ρB)) -
            ρS) / 2 ≤ 2 * sE ^ 2 := by sorry
