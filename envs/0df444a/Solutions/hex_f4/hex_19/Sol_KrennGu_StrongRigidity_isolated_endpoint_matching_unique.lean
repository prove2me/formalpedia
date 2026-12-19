-- Prove2me | solution 1 for KrennGu.StrongRigidity.isolated_endpoint_matching_unique
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T20:35:56.328263+00:00
-- url     : https://prove2.me/submissions/7620b24f-e4ac-48d3-852a-61839275c81a

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_72.hex_ce.Def_KrennGu_StrongRigidity

set_option autoImplicit false

open KrennGu KrennGu.StrongRigidity in
theorem solution {F : Type*} [Zero F] {N D : ℕ}
    (W : WeightsN N D F) (ι : Fin N → Fin D)
    (M K : Fin N → Fin N)
    (hKinv : Function.Involutive K) (hKne : ∀ u, K u ≠ u)
    (hKsupport : ∀ u, W (mkEdge u (K u) (ι u) (ι (K u))) ≠ 0)
    (hiso : ∀ u,
      EndpointRowIsolated W u (ι u) (M u) ∨
      EndpointRowIsolated W (M u) (ι (M u)) u) : K = M := by
  funext u
  rcases hiso u with hu | hv
  · by_contra hne
    exact hKsupport u (hu (K u) (hKne u) hne (ι (K u)))
  · have hpartner : K (M u) = u := by
      by_contra hne
      exact hKsupport (M u)
        (hv (K (M u)) (hKne (M u)) hne (ι (K (M u))))
    have h := congrArg K hpartner
    rw [hKinv (M u)] at h
    exact h.symm
