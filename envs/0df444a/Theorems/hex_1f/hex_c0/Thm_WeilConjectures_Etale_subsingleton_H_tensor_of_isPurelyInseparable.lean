-- Prove2me | Theorems.hex_1f.hex_c0.Thm_WeilConjectures_Etale_subsingleton_H_tensor_of_isPurelyInseparable
-- name    : WeilConjectures.Etale.subsingleton_H_tensor_of_isPurelyInseparable
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:05.483164+00:00
-- url     : https://prove2.me/theorems/1fc06470-0e01-50b6-8c7d-591b8ffec73b
-- title:
--   Étale cohomology is unchanged by a purely inseparable extension
-- statement:
--   Let $K/K_s$ be purely inseparable, $R\to K_s$, and $B$ an $R$-algebra. If $H^v(\operatorname{Spec}(B\otimes_RK_s),\Lambda)$ has at most one element, so does $H^v(\operatorname{Spec}(B\otimes_RK),\Lambda)$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 45.2 (tag 04DZ), topological invariance of the étale site, p. 65. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale

theorem WeilConjectures.Etale.subsingleton_H_tensor_of_isPurelyInseparable (R B Ks K : Type) [CommRing R] [CommRing B]
    [Field Ks] [Field K] [Algebra R B] [Algebra R Ks] [Algebra R K] [Algebra Ks K]
    [IsScalarTower R Ks K] [IsPurelyInseparable Ks K] (Λ : Ab.{1}) (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (.of (B ⊗[R] Ks)))
      (const (Spec (.of (B ⊗[R] Ks))) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec (.of (B ⊗[R] K)))
      (const (Spec (.of (B ⊗[R] K))) Λ) v) := by sorry
