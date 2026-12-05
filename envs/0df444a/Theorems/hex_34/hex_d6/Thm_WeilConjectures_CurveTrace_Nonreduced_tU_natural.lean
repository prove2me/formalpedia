-- Prove2me | Theorems.hex_34.hex_d6.Thm_WeilConjectures_CurveTrace_Nonreduced_tU_natural
-- name    : WeilConjectures.CurveTrace.Nonreduced.tU_natural
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:34:28.508637+00:00
-- url     : https://prove2.me/theorems/34d695f9-48e6-550b-b34e-7f806a7d2866
-- title:
--   The transfer is natural in the coefficient sheaf
-- statement:
--   Let $j:U\to Q$ be an open immersion, $p:Q\to P$ finite with $pj$ flat of finite presentation, $\psi:F\to G$ sheaves on $P$, $\kappa:W\to(pj)^*F$ and $z\in H^2(Q,j_!W)$. Then $H^2(\psi)$ of the transfer of $\kappa z$ equals the transfer for $G$ of $(\kappa\circ(pj)^*\psi)z$.
--   `compactTransfer j p F` is the transfer $H^2(Q,j_!(pj)^*F)\to H^2(P,F)$ induced in degree $2$ by the supported trace of the open-in-finite model $(j,p)$ (SGA 4, Exp. XVII, 6.2.3).
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.3, pp. 263–264. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_8a.hex_3b.Def_WeilConjectures_CurveTrace_Nonreduced_CompactTransferHeavy
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Mathlib

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

open WeilConjectures.PoincareDuality.TraceFK (compactH)

theorem WeilConjectures.CurveTrace.Nonreduced.tU_natural {U Q P : Scheme.{0}} (j : U ⟶ Q) [IsOpenImmersion j] (p : Q ⟶ P) [IsFinite p]
    [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)] {F G : SmallEtaleAbelianSheaf P} (ψ : F ⟶ G)
    {W : SmallEtaleAbelianSheaf U} (κ : W ⟶ (smallEtalePullback (j ≫ p)).obj F) (z : (compactH j 2).obj W) :
    Sheaf.H.map ψ 2 (compactTransfer j p F ((compactH j 2).map κ z)) =
      compactTransfer j p G ((compactH j 2).map (κ ≫ (smallEtalePullback (j ≫ p)).map ψ) z) := by sorry
