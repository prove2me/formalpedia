-- Prove2me | Theorems.hex_1b.hex_d3.Thm_ZeroCapacityChannels_theorem_som
-- name    : ZeroCapacityChannels.theorem_som
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:48.019757+00:00
-- url     : https://prove2.me/theorems/1bd38f35-e5c9-54af-bf54-29883d379c74
-- title:
--   Theorem (SOM p. 2) (corrected: $I(X;B)$ for the printed $I(X,B)$) — an erasure channel of dimension $\sum_x\operatorname{rank}\rho_x$ turns ½ private into coherent information
-- statement:
--   Let $\mathcal N$ be a channel with input $A$, output $B$ and environment $E$, and $\{p_x,\rho^A_x\}$ a finite ensemble. Let $A_e$ be the 50% erasure channel whose input $C$ has dimension equal to the sum of the ranks of the states $\rho^A_x$. Then there is a state $\rho^{AC}$ such that
--   $$I_c(\mathcal N\otimes A_e,\rho^{AC})=\tfrac12\big(I(X;B)-I(X;E)\big),$$
--   where the mutual informations are evaluated on $\rho^{XBE}=\sum_xp_x|x\rangle\langle x|^X\otimes\rho^{BE}_x$.
--
--   Differences from the source:
--   - correction: Ic(N ⊗ Ae, ρ^{AC}) = ½(I(X, B) − I(X; E)) → coherentInfo … ρ = privInfoEnsemble N E / 2, i.e. ½(I(X;B) − I(X;E)); reason: typo: the comma is a semicolon; the proof's last line (S4, SOM p. 3) and the bound on SOM p. 1 read I(X;B) − I(X;E)
--   - encoding: a 50%-erasure channel with input space C of dimension Σ_x rank ρ_x → halfErasure (Fin (∑ x, (E.ρ x).rank)); reason: the erasure channel on a space of exactly that dimension
--   - encoding: ensemble {p_x, ρ^A_x} → Ensemble a: Fin k-indexed probabilities and density matrices, any k; reason: a finite ensemble as on SOM p. 1
--   - encoding: a quantum channel N with input A, output B and environment E → WildeQIT.QChannel Kraus family (finite index ι, Σ K†K = I); E is the Kraus index of the Kraus-built Stinespring isometry Σ_k K_k ⊗ |k⟩; reason: every finite-dimensional channel has a Kraus form, and all Stinespring environments give the same entropies; same instances
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, Theorem (unnumbered, SOM p. 2)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_06.hex_80.Def_ZeroCapacityChannels_Basics
import Definitions.hex_23.hex_a8.Def_ZeroCapacityChannels_coherentInfo
import Definitions.hex_2f.hex_e5.Def_ZeroCapacityChannels_privateInfo
import Definitions.hex_b9.hex_bd.Def_ZeroCapacityChannels_IsSymmetricChannel
import Definitions.hex_19.hex_25.Def_ZeroCapacityChannels_QA
import Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
import Definitions.hex_5a.hex_c4.Def_ZeroCapacityChannels_IsPPTChannel
import Definitions.hex_2d.hex_fc.Def_ZeroCapacityChannels_IsPrivateHorodecki

/-!
Smith, Yard, arXiv:0807.4935v2, Theorem (unnumbered), SOM p. 2 (PDF 16): "Theorem: Given an
ensemble `{p_x, ρ^A_x}` and a channel `N` with input `A`, output `B` and environment `E`, let
`A_e` be a 50%-erasure channel with input space `C` of dimension equal to the sum of the ranks of
the states `ρ^A_x`. Then there is a state `ρ^{AC}` such that
`Ic(N ⊗ A_e, ρ^{AC}) = ½ (I(X, B) − I(X; E))`." (`I(X, B)` is a typo for `I(X; B)`: the proof,
Eq. (S4), SOM p. 3, ends with `½ (I(X; B) − I(X; E))`.)
-/

namespace ZeroCapacityChannels

/-- **Theorem (SOM p. 2).** Let `N : A → B` be a channel with environment `E` and
`{p_x, ρ^A_x}` a finite ensemble. Let `A_e` be the 50% erasure channel whose input `C` has
dimension `r = ∑_x rank ρ^A_x`. Then some state `ρ^{AC}` satisfies
`Ic(N ⊗ A_e, ρ^{AC}) = ½ (I(X;B) − I(X;E))`, the mutual informations evaluated on
`∑_x p_x |x⟩⟨x| ⊗ ρ^{BE}_x`. -/
theorem theorem_som {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (N : WildeQIT.QChannel a b) (E : Ensemble a) :
    ∃ ρ : Matrix (a × Fin (∑ x, (E.ρ x).rank)) (a × Fin (∑ x, (E.ρ x).rank)) ℂ,
      IsDensity ρ ∧
        coherentInfo (tensorChannel N (halfErasure (Fin (∑ x, (E.ρ x).rank)))) ρ =
          privInfoEnsemble N E / 2 := by sorry

end ZeroCapacityChannels
