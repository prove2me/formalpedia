-- Prove2me | Theorems.hex_2b.hex_db.Thm_WeilConjectures_TraceFormula_Lam_abHomEquiv_naturality
-- name    : WeilConjectures.TraceFormula.Lam.abHomEquiv_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:52:08.10335+00:00
-- url     : https://prove2.me/theorems/2bdb475a-2bc5-57fa-aac9-a2e3c6cb1604
-- title:
--   Naturality of the homology of torsion complexes as concrete complexes
-- statement:
--   The identification of the homology of a complex of $n$-torsion abelian groups with that of the associated concrete $\mathbb Z/n$-complex is natural for semilinear chain maps over a ring map $\mathbb Z/n\to\mathbb Z/n'$.
-- source:
--   Auxiliary lemma of this formalization (ℓ-adic trace formula, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c8.hex_6d.Def_WeilConjectures_TraceFormula_CorollaryLamCx
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Lam
open CategoryTheory CategoryTheory.Limits WeilConjectures.TraceFormula.Model
universe v
variable {K K' : CochainComplex Ab.{v} ℤ} (φ : K ⟶ K') (q : ℕ)
variable {n n' : ℕ} [NeZero n] [NeZero n'] {hK : ∀ (q : ℕ) (x : K.X (q : ℤ)), n • x = 0}
  {hK' : ∀ (q : ℕ) (x : K'.X (q : ℤ)), n' • x = 0}
omit [NeZero n] [NeZero n']

theorem WeilConjectures.TraceFormula.Lam.abHomEquiv_naturality (hK0 : IsZero (K.X (-1))) (hK0' : IsZero (K'.X (-1)))
    {σ : ZMod n →+* ZMod n'} (f : ∀ i, (abCx K n hK).X i →ₛₗ[σ] (abCx K' n' hK').X i)
    (hf : Cx.IsChain (abCx K n hK) (abCx K' n' hK') f) (hcoe : ∀ i x, f i x = φ.f (i : ℤ) x)
    (x : K.homology (q : ℤ)) :
    abHomEquiv n' hK' hK0' q (HomologicalComplex.homologyMap φ (q : ℤ) x) =
      Cx.Hmap hf q (abHomEquiv n hK hK0 q x) := by sorry
