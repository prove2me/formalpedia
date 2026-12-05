-- Prove2me | Theorems.hex_46.hex_37.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_allBC_global
-- name    : WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_global
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:01.618479+00:00
-- url     : https://prove2.me/theorems/4637c29d-bb25-5861-844b-4c14ec0c0052
-- title:
--   Finite étaleness descends to a finitely generated subalgebra (global form)
-- statement:
--   Let $R_0$ be noetherian and $g:Y\to Z$, $Z\to\operatorname{Spec}R_0$ quasi-compact, quasi-separated, locally of finite type. If the base change of $g$ to $Z_B$ is finite étale for an $R_0$-algebra $B$ (after all base changes), then the same holds over a finitely generated $R_0$-subalgebra of $B$.
-- source:
--   EGA IV₃, 8.10.5 (x) and EGA IV₄, 17.7.8 (ii); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.LimitDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]

theorem WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_global [IsNoetherianRing R₀] {Y Z Z_B : Scheme.{u}} (g : Y ⟶ Z)
    (fZ : Z ⟶ Spec (CommRingCat.of R₀)) [QuasiCompact fZ] [QuasiSeparated fZ]
    [LocallyOfFiniteType fZ] [QuasiCompact g] [QuasiSeparated g] [LocallyOfFiniteType g]
    {iB : Z_B ⟶ Z} {sB : Z_B ⟶ Spec (CommRingCat.of B)}
    (hsqB : IsPullback iB sB fZ (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))))
    (hB : AllBC FinEt g iB) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      ∀ {Z' : Scheme.{u}} (i : Z' ⟶ Z) (s : Z' ⟶ Spec (CommRingCat.of T')),
        IsPullback i s fZ (Spec.map (CommRingCat.ofHom (algebraMap R₀ T'))) → AllBC FinEt g i := by sorry
