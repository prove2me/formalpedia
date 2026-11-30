-- Prove2me | Theorems.hex_1c.hex_9d.Thm_RamanujanLiftTower136_Tower_dyadic_splitting
-- name    : RamanujanLiftTower136.Tower.dyadic_splitting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:08:17.916132+00:00
-- url     : https://prove2.me/theorems/1c9d1201-2899-5725-a160-75676b4b6407
-- title:
--   Dyadic splitting $\psi:D_Q\simeq M_2(\mathbb Q_2)$ with $\psi(O_Q)=M_2(\mathbb Z_2)$
-- statement:
--   Let $F=\mathbb Q(\sqrt{17})$, $D=\left(\frac{-1,-3}{F}\right)$, $O=O_F\langle 1,i,u,v\rangle$ the explicit maximal order, and let $Q=(2,\omega)$ be the dyadic prime of $O_F$ with $\omega=\frac{1+\sqrt{17}}2$, so that $F_Q\cong\mathbb Q_2$. Let $\psi:D\to M_2(\mathbb Q_2)$ be the explicit embedding of equation (3.8), sending $i,j$ to the matrices built from the $2$-adic roots $\alpha$ and $z$. Then $\psi$ extends to a ring isomorphism
--
--   $$\psi:D_Q\xrightarrow{\ \sim\ }M_2(\mathbb Q_2),\qquad \psi(O_Q)=M_2(\mathbb Z_2),$$
--
--   which agrees with the canonical splitting, and under which the reduced norm and reduced trace of $D_Q$ become the determinant and trace of matrices.
--
--   This is the dyadic part of Proposition 3.1 of the source; it identifies the completed base order with $M_2(\mathbb Z_2)$ and is the coordinate system for the dyadic action defining the graphs of the tower.
--
--   **Formalization Note** The isomorphism is a ring isomorphism $e$ with $e(x_Q)=\psi(x)$ for every global $x\in D$; reduced norm and trace are expressed through the scalar embedding $F_Q\to D_Q$ followed by $e$ and taking the $(0,0)$ entry.
-- source:
--   Olga Kharlampovich, Igor Pak, Alina Vdovina, STOC 2027 submission #136 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/136.pdf, p.11 (PDF p.12), Proposition 3.1 (dyadic splitting psi: D_Q ~ M_2(Q_2), psi(O_Q) = M_2(Z_2), nrd/trd = det/trace)

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem dyadic_splitting :
  ∀ R : Place, R.asIdeal = Q →
    ∃ e : LocalD R ≃+* Matrix (Fin 2) (Fin 2) ℚ_[2],
      (∀ x, e (localize R x) = psi x) ∧
      (∀ x, localSplitting R x = e x) ∧
      e '' completed (orderLattice : Set D) R = {a | ∀ i j, ‖a i j‖ ≤ 1} ∧
      (∀ x, Matrix.det (e x) = (e (algebraMap (LocalField R) (LocalD R) (localNrd R x))) 0 0) ∧
      (∀ x, Matrix.trace (e x) = (e (algebraMap (LocalField R) (LocalD R) (localTrd R x))) 0 0) := by sorry
end RamanujanLiftTower136.Tower
