-- Prove2me | Theorems.hex_1d.hex_90.Thm_WeilConjectures_P1Proper_Assembly_closedFibreVanishingDeg1_of_P1
-- name    : WeilConjectures.P1Proper.Assembly.closedFibreVanishingDeg1_of_P1
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:18.864013+00:00
-- url     : https://prove2.me/theorems/1d9097fa-7b1d-50b6-a572-121cbe09effe
-- title:
--   Vanishing of $H^1$ on the closed fibre of $\mathbb P^1$
-- statement:
--   For a local ring $A$ with maximal ideal $\mathfrak m$ and residue field $\kappa$, $p:\mathbb P^1_A\to\operatorname{Spec}A$ is the projection and $i:\mathbb P^1_\kappa\to\mathbb P^1_A$ the closed fibre. `TorsorClassHyp M` says that there are maps $\mathrm{cl}_X$ from finite étale $M$-torsors over $X$ to $H^1(X,M)$, for all schemes $X$, which are surjective, vanish exactly on the torsors with a section, and are compatible with pullback along equivariant cartesian squares (Lean `TorsorClass`). Let $A$ be noetherian henselian local with `TorsorClassHyp M` for every finite $M$ and `ESurj0A48 A`. For every injective sheaf $J$ on $\mathbb P^1_A$ and $n\neq0$, $H^1(\mathbb P^1_\kappa,i^*(J[n]))=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 85.2 (tag 0A5H) and its proof, p. 161. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_53.Def_WeilConjectures_Etale_ClosedFibreP1Vanishing
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G

open WeilConjectures WeilConjectures.P1Proper
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Proper.Torsor0A5G
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
variable {X Y : Scheme.{0}} (π : Y ⟶ X) (n : ℕ)
variable {A : Type} [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
set_option maxHeartbeats 1600000

theorem WeilConjectures.P1Proper.Assembly.closedFibreVanishingDeg1_of_P1 (hT : ∀ (M : Ab.{1}) [Finite M], TorsorClassHyp M)
    (hE : ESurj0A48 A) : P1BaseChange.ClosedFibreVanishingDeg1 A (IsLocalRing.maximalIdeal A) := by sorry
