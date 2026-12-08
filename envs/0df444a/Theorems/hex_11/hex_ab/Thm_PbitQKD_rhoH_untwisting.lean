-- Prove2me | Theorems.hex_11.hex_ab.Thm_PbitQKD_rhoH_untwisting
-- name    : PbitQKD.rhoH_untwisting
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:22.278143+00:00
-- url     : https://prove2.me/theorems/11abc7b7-2262-5ca0-aa8a-9bf404eff3a6
-- title:
--   Sec. IV, Eqs. (18)-(20) (corrected: Eq. (14) Bell states; left factor of (20) is $CZ_{A,A'}$) — untwisting $\rho_H$ gives $\sigma_{AB}$
-- statement:
--   For all $p,\kappa\in[0,1]$:
--
--   (a) there is a unitary $V_1$ on $A'B'$ with $|00\rangle\mapsto|00\rangle$, $|11\rangle\mapsto|11\rangle$, $|\psi_2\rangle\mapsto|01\rangle$, $|\psi_3\rangle\mapsto|10\rangle$ (Eq. (19)), and a unitary $V_2$ with $|\chi_+\rangle\mapsto|00\rangle$, $|\chi_-\rangle\mapsto|11\rangle$;
--
--   (b) for all such $V_1,V_2$, the operator $U_H=CZ_{A,A'}\cdot\big((|00\rangle\langle00|+|11\rangle\langle11|)_{AB}\otimes V_1+(|01\rangle\langle01|+|10\rangle\langle10|)_{AB}\otimes V_2\big)$ is a twisting operator of the form (2) and is unitary;
--
--   (c) $\operatorname{Tr}_{A'B'}(U_H\rho_H(p,\kappa)U_H^\dagger)=\sigma_{AB}=(1-\kappa)(p\psi_0+(1-p)\psi_2)+\kappa I/4$ (Eq. (18)).
--
--   Differences from the source:
--   - correction: Eq. (14) prints |ψ_{2,3}⟩ = (|01⟩ ± |01⟩)/√2 → bell 2, bell 3 = (|01⟩ ± |10⟩)/√2 (the Bell states); reason: evidence: Eq. (19) requires |00⟩, |11⟩, ψ2, ψ3 orthonormal and the operational branches (σx_B Φ = ψ2) need the Bell states; the printed vectors are 0 and √2|01⟩, not a Bell basis
--   - correction: Eq. (20) left factor |11⟩⟨11|_AB ⊗ σ_{zA′} ⊗ I_{B′} → CZ_{A,A′} = |0⟩⟨0|_A ⊗ I + |1⟩⟨1|_A ⊗ σ_{zA′} (czAA); reason: evidence: the printed factor is not unitary, and completed as a gate controlled on |11⟩_AB it does not give (18); the text calls it 'effectively a controlled-σz from A′ to A', which gives (18) exactly (checked numerically at p ∈ {0.3, √2/(1+√2)}, κ ∈ {0, 0.1})
--   - reading: V2 transforms |χ+,−⟩ to |00⟩, |11⟩ → every unitary V2 with these two images (any completion on the orthogonal complement); reason: the A′B′ parts of the ψ2, ψ3 components lie in span{χ±} and I/16 is invariant, so (18) holds for every completion
-- source:
--   Horodecki, Horodecki, Horodecki, Leung, Oppenheim, arXiv:quant-ph/0608195v4, Sec. IV, untwisting of ρH, Eqs. (18)-(20) (p. 11), p. 11

import Mathlib
import Definitions.hex_67.hex_13.Def_PbitQKD_Twisting
import Definitions.hex_df.hex_7a.Def_PbitQKD_RhoH

open Matrix

namespace PbitQKD

/-- **Sec. IV, untwisting of `ρ_H`, Eqs. (18)-(20)** (Horodecki, Horodecki, Horodecki, Leung,
Oppenheim, arXiv:quant-ph/0608195v4, p. 11). For all `p, κ ∈ [0, 1]`:
(a) there is a unitary `V_1` on `A'B'` with `|00⟩ ↦ |00⟩`, `|11⟩ ↦ |11⟩`, `|ψ_2⟩ ↦ |01⟩`,
`|ψ_3⟩ ↦ |10⟩` (Eq. (19)), and a unitary `V_2` with `|χ_+⟩ ↦ |00⟩`, `|χ_−⟩ ↦ |11⟩`;
(b) for all such `V_1, V_2`, the operator
`U_H = CZ_{A,A'} · ((|00⟩⟨00| + |11⟩⟨11|)_{AB} ⊗ V_1 + (|01⟩⟨01| + |10⟩⟨10|)_{AB} ⊗ V_2)` (Eq. (20),
left factor the controlled-`σ_z` between `A` and `A'`) is a twisting operator of the form (2) (in
particular unitary), and
(c) `Tr_{A'B'}(U_H ρ_H(p, κ) U_H†) = σ_{AB} = (1 − κ)(p ψ_0 + (1 − p) ψ_2) + κ I/4` (Eq. (18)). -/
theorem rhoH_untwisting (p κ : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) :
    ((∃ V1 : Matrix Q2 Q2 ℂ, V1 ∈ Matrix.unitaryGroup Q2 ℂ ∧
        V1 *ᵥ ket2 0 0 = ket2 0 0 ∧ V1 *ᵥ ket2 1 1 = ket2 1 1 ∧
        V1 *ᵥ bell 2 = ket2 0 1 ∧ V1 *ᵥ bell 3 = ket2 1 0) ∧
      (∃ V2 : Matrix Q2 Q2 ℂ, V2 ∈ Matrix.unitaryGroup Q2 ℂ ∧
        V2 *ᵥ chiPlus = ket2 0 0 ∧ V2 *ᵥ chiMinus = ket2 1 1)) ∧
    ∀ V1 V2 : Matrix Q2 Q2 ℂ, V1 ∈ Matrix.unitaryGroup Q2 ℂ → V2 ∈ Matrix.unitaryGroup Q2 ℂ →
      V1 *ᵥ ket2 0 0 = ket2 0 0 → V1 *ᵥ ket2 1 1 = ket2 1 1 →
      V1 *ᵥ bell 2 = ket2 0 1 → V1 *ᵥ bell 3 = ket2 1 0 →
      V2 *ᵥ chiPlus = ket2 0 0 → V2 *ᵥ chiMinus = ket2 1 1 →
      (IsTwisting (d := 2) (K := Q2) (untwistH V1 V2) ∧
        untwistH V1 V2 ∈ Matrix.unitaryGroup Reg ℂ) ∧
      traceShield (untwistH V1 V2 * rhoH p κ * (untwistH V1 V2)ᴴ) = sigmaAB p κ := by sorry

end PbitQKD
