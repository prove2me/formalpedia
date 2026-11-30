-- Prove2me | Theorems.hex_0f.hex_84.Thm_ConstGapCircuits_CG_su2_generators
-- name    : ConstGapCircuits.CG.su2_generators
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:30.112117+00:00
-- url     : https://prove2.me/theorems/0f845e17-5153-4b33-9efd-8867f52ea0ef
-- title:
--   Infinitesimal generators of a Pauli triangle
-- statement:
--   Let $n\ge1$, $\rho$ a continuous unitary representation of $\mathrm{SU}(2^n)$, and $P,Q$ anticommuting Pauli strings with phase-free product $R$. Then there are Hermitian matrices $A,B,C$ and a unitary $U$ such that
--
--   1. $[A,B]=2iC$, $[B,C]=2iA$, $[C,A]=2iB$;
--   2. $UAU^\dagger=B$, $UBU^\dagger=C$, $UCU^\dagger=A$;
--   3. a vector is invariant under the circle $\{e^{i\theta P}\}$ iff it lies in $\ker A$, and likewise for $Q$ with $B$ and for $R$ with $C$.
--
--   Here $A=\rho_*(P)$, $B=\rho_*(Q)$ and $C=\pm\rho_*(R)$ are the infinitesimal generators of the one-parameter groups $\theta\mapsto\rho(e^{i\theta S})$, and $U=\rho(g)$ for the element $g=e^{-i\pi P/4}e^{-i\pi Q/4}$ cyclically permuting the triangle. This is the passage from the group $L_\Theta$ to its Lie algebra $\mathfrak{su}(2)$ used in the proof of Lemma 3.13 of the source.
-- source:
--   Baer--Haah, Random unitary circuits with constant spectral gap (STOC 2027 submission #15), Section 3 (su(2)-triangles, eq. (3.7)) and Lemma 3.13

import Definitions.hex_f5.hex_55.Def_ConstGapCircuits_CG_pauliComb
open scoped ComplexOrder

namespace ConstGapCircuits

theorem CG.su2_generators (n : ℕ) (hn : 1 ≤ n) (ρ : UnitaryRep (SU n))
    (p q : Fin n → Fin 4) (hpq : CG.anti p q) :
    ∃ A B C U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ,
      A.IsHermitian ∧ B.IsHermitian ∧ C.IsHermitian ∧
      A * B - B * A = (2 * Complex.I) • C ∧ B * C - C * B = (2 * Complex.I) • A ∧
      C * A - A * C = (2 * Complex.I) • B ∧
      U ∈ Matrix.unitaryGroup (Fin ρ.dim) ℂ ∧
      U * A * star U = B ∧ U * B * star U = C ∧ U * C * star U = A ∧
      (∀ v, Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles p) ρ) v = v ↔
        Matrix.mulVec A v = 0) ∧
      (∀ v, Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles q) ρ) v = v ↔
        Matrix.mulVec B v = 0) ∧
      (∀ v, Matrix.mulVec (subgroupProjector (thetaSubgroup (MonoidHom.id (SU n)) circleAngles (CG.pmul p q)) ρ) v = v ↔
        Matrix.mulVec C v = 0) := by sorry

end ConstGapCircuits
