-- Prove2me | Theorems.hex_2a.hex_93.Thm_RamanujanLiftTower136_Tower_local_norm_surjective_diag
-- name    : RamanujanLiftTower136.Tower.local_norm_surjective_diag
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:16:56.986439+00:00
-- url     : https://prove2.me/theorems/2a93e329-26a0-51b1-bd5f-e342092f44c5
-- title:
--   $\mathrm{diag}(u,1)$ is a unit of the local Eichler order with reduced norm $u$
-- statement:
--   This is the local computation in the proof of Proposition 5.1 showing that reduced norms of local unit groups of the Eichler orders are surjective onto local units.
--
--   Let $R$ be a finite prime of $F$, let $m\ge0$, and let $u\in\mathcal O_{F,R}^\times$ be a local unit. Consider the standard local Eichler order of level $2^m$,
--   $$\Big\{\begin{pmatrix}a&b\\c&d\end{pmatrix}: a,b,c,d\in\mathcal O_{F,R},\ c\in 2^m\mathcal O_{F,R}\Big\}.$$
--   The diagonal matrices
--   $$\operatorname{diag}(u,1),\qquad \operatorname{diag}(u^{-1},1)$$
--   both lie in this order and are mutually inverse, so $\operatorname{diag}(u,1)$ is a unit of the order. Its determinant, which is its reduced norm, equals $u$.
--
--   Consequently $\operatorname{nrd}((E_n)_R^\times)=\mathcal O_{F,R}^\times$ for every $n$ and every $R$. Hence $\operatorname{nrd}(U_n)=\prod_R\mathcal O_{F,R}^\times=\operatorname{nrd}(U_0)$, which is how norm-character functions invariant under $U_n$ descend to $\mathrm{Cl}(E_0)$.
--
--   **Formalization Note** The standard order is the platform's `localStandard R m`. Since $2$ is a unit at $R\ne Q$, the same set is the full matrix order there.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, proof of Proposition 5.1: 'At every finite prime ideal R, the reduced norms of (E_n)_R^× are all of O_{F,R}^×. Indeed, after conjugation the Eichler order contains diag(u, 1) and its inverse for every local scalar unit u, and reduced norm is determinant. Hence nrd(U_n) = ∏_R O_{F,R}^× = nrd(U_0).'

import Definitions.hex_37.hex_07.Def_RamanujanLiftTower136_Tower_Ideals

namespace RamanujanLiftTower136.Tower
theorem local_norm_surjective_diag :
    ∀ (R : Place) (m : ℕ) (u : (LocalIntegers R)ˣ),
    (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) ∈
        localStandard R m ∧
    (!![(((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R), 0; 0, 1] :
        Matrix (Fin 2) (Fin 2) (LocalField R)) ∈ localStandard R m ∧
    (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] : Matrix (Fin 2) (Fin 2) (LocalField R)) *
      !![(((u⁻¹ : (LocalIntegers R)ˣ) : LocalIntegers R) : LocalField R), 0; 0, 1] = 1 ∧
    Matrix.det (!![((u : LocalIntegers R) : LocalField R), 0; 0, 1] :
      Matrix (Fin 2) (Fin 2) (LocalField R)) = ((u : LocalIntegers R) : LocalField R) := by sorry
end RamanujanLiftTower136.Tower
