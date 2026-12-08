-- Prove2me | Theorems.hex_0e.hex_d3.Thm_ModiDiscord_geometric_discord_dephasing
-- name    : ModiDiscord.geometric_discord_dephasing
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:49:04.681011+00:00
-- url     : https://prove2.me/theorems/0ed3a204-057d-56ff-b12b-388335d965b1
-- title:
--   Sec. II.G, Eq. (28) — geometric discord is the Hilbert-Schmidt distance to the optimally dephased state (CQ and CC)
-- statement:
--   For every finite-dimensional state $\rho_{AB}$:
--   $$D_G=\min_{\chi\ \mathrm{CQ}}\|\rho-\chi\|^2=\min_{\{\Pi_a\}}\Big\|\rho-\sum_a(\Pi_a\otimes1)\rho(\Pi_a\otimes1)\Big\|^2,$$
--   the minimum over complete rank-one projective measurements $\{\Pi_a\}$ of $A$, attained by $\rho$ dephased in some basis; and the distance $\min_{\chi\ \mathrm{CC}}\|\rho-\chi\|^2$ to classical-classical states equals $\min_{\{\Pi_a\},\{\Pi_b\}}\|\rho-\sum_{a,b}(\Pi_a\otimes\Pi_b)\rho(\Pi_a\otimes\Pi_b)\|^2$, attained by a two-sided dephasing of $\rho$.
--
--   Differences from the source:
--   - reading: the set C of classical states; the proof is given for a basis {|k⟩} and 'the same argument applies to measurements Π_a ⊗ 1 and therefore to classical-quantum states' → two clauses: C the CQ states with one-sided dephasing, and C the CC states with product dephasing Π_a ⊗ Π_b; reason: Eq. (27) is stated for either set; the page's argument covers both (the product basis is a basis {|k⟩})
--   - encoding: ‖ρ − χ‖² = tr[(ρ − χ)²] → hsNormSq (ρ − χ) = Re tr((ρ − χ)†(ρ − χ)); reason: equal for Hermitian ρ − χ; same values
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.G, Eq. (28), p. 8

import Definitions.hex_76.hex_1e.Def_ModiDiscord_Distance

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Geometric discord is attained by dephasing** (Modi et al., arXiv:1112.6238v3, Sec. II.G,
Eqs. (27)-(28), p. 8). For every finite-dimensional state `ρ_AB`, the geometric quantum discord
`min_{χ CQ} ‖ρ − χ‖²` equals `min_{Π_a} ‖ρ − Σ_a (Π_a ⊗ 1) ρ (Π_a ⊗ 1)‖²` over complete rank-one
projective measurements of `A`, and the minimum is attained by `ρ` dephased in some basis; likewise
the distance to classical-classical states equals the minimum over product projectors
`Π_a ⊗ Π_b` and is attained by a two-sided dephasing of `ρ`. -/
theorem geometric_discord_dephasing {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    geomDiscordCQ ρ = sInf {x : ℝ | ∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A),
        x = hsNormSq (ρ - dephaseA e ρ)} ∧
    (∃ e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A), geomDiscordCQ ρ = hsNormSq (ρ - dephaseA e ρ)) ∧
    geomDiscordCC ρ = sInf {x : ℝ | ∃ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A))
        (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)), x = hsNormSq (ρ - dephaseAB e f ρ)} ∧
    (∃ (e : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (f : OrthonormalBasis B ℂ (EuclideanSpace ℂ B)),
        geomDiscordCC ρ = hsNormSq (ρ - dephaseAB e f ρ)) := by sorry

end ModiDiscord
