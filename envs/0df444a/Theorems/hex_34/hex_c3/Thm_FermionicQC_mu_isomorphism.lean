-- Prove2me | Theorems.hex_34.hex_c3.Thm_FermionicQC_mu_isomorphism
-- name    : FermionicQC.mu_isomorphism
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:16.028694+00:00
-- url     : https://prove2.me/theorems/34c3aa28-d00c-5d99-80f5-b4fdec8b8614
-- title:
--   Sec. 8, the isomorphism µ (p. 15) — The isomorphism µ: unitary J : H₀ → L intertwining Bₖ, Aⱼₖ with B̃ₖ, Ãⱼₖ
-- statement:
--   For a connected graph, orientation and edge orders: $\tilde B_k$ and $\tilde A_{jk}$ commute with every stabilizer $\tilde C$; there is a unitary $J:H_0\to L$ ($J^\dagger J=1$, range $L$) with $JB_k|_{H_0}=\tilde B_kJ$ and $JA_{jk}|_{H_0}=\tilde A_{jk}J$ for all vertices and edges; any two such $J$ differ by a phase $e^{i\theta}$; and $\mu(X)=JXJ^\dagger$ is a *-algebra isomorphism of $L(H_0)$ onto the operators on $L$ (those $Y$ with $Y=P_LYP_L$, $P_L=JJ^\dagger$), with $\mu(B_k|_{H_0})=\tilde B_k|_L$, $\mu(A_{jk}|_{H_0})=\tilde A_{jk}|_L$.
--
--   Differences from the source:
--   - encoding: L(L), operators on the code subspace → {Y | Y = P_L Y P_L}; reason: the operators on L extended by 0 on L^⊥
--   - encoding: J : H_0 → L unitary → a matrix with columns indexed by the even basis strings, Jᴴ J = 1, range = L; reason: same map
--   - encoding: Γ = (M, E) connected, unoriented; orientation ε; vertex-wise edge orders → SimpleGraph (Fin m), G.Connected; ε : Fin m → Fin m → ℤ with IsOrientation; rk with IsEdgeOrder (injective ranks on neighbours); reason: every orientation and every linear order of incident edges is of this form
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 8, the isomorphism µ (p. 15)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_23.hex_ae.Def_FermionicQC_EdgeCode

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 8, the isomorphism µ (p. 15).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 8, the isomorphism `µ`** (p. 15). `B̃_k` and `Ã_jk` commute with every `C̃`; there is a unitary map
`J : H_0 → L` with `J B_k|_{H_0} = B̃_k J` and `J A_jk|_{H_0} = Ã_jk J` (so `µ(B_k) = B̃_k|_L`, `µ(A_jk) = Ã_jk|_L`); it is
unique up to an overall phase; and `µ(X) = J X J†` is a *-algebra isomorphism of `L(H_0)` onto the operators on `L`
(those `Y` with `Y = P_L Y P_L`, `P_L = J J†`). -/
theorem mu_isomorphism (m : ℕ) (G : SimpleGraph (Fin m)) (hG : G.Connected) (ε : Fin m → Fin m → ℤ) (rk : Fin m → Fin m → ℕ)
    (hε : IsOrientation G ε) (hrk : IsEdgeOrder G rk) :
    (∀ (v : Fin m) (w : G.Walk v v) (k : Fin m), bTilde G k * cycleOp G ε rk w = cycleOp G ε rk w * bTilde G k) ∧
    (∀ (v : Fin m) (w : G.Walk v v) (j k : Fin m), G.Adj j k →
      aTilde G ε rk j k * cycleOp G ε rk w = cycleOp G ε rk w * aTilde G ε rk j k) ∧
    (∃ J : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ, IsMuMap G ε rk J) ∧
    (∀ J J' : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ, IsMuMap G ε rk J → IsMuMap G ε rk J' → ∃ θ : ℝ, J' = Complex.exp (↑θ * Complex.I) • J) ∧
    ∀ (J : Matrix (G.edgeSet → Fin 2) (EvenIdx m) ℂ), IsMuMap G ε rk J →
      (∀ X Y : Matrix (EvenIdx m) (EvenIdx m) ℂ, J * (X * Y) * Jᴴ = (J * X * Jᴴ) * (J * Y * Jᴴ)) ∧
      (∀ X : Matrix (EvenIdx m) (EvenIdx m) ℂ, J * Xᴴ * Jᴴ = (J * X * Jᴴ)ᴴ) ∧
      Function.Injective (fun X : Matrix (EvenIdx m) (EvenIdx m) ℂ => J * X * Jᴴ) ∧
      ∀ Y : EOp G.edgeSet, (∃ X : Matrix (EvenIdx m) (EvenIdx m) ℂ, Y = J * X * Jᴴ) ↔ Y = J * Jᴴ * Y * (J * Jᴴ) := by sorry

end FermionicQC
