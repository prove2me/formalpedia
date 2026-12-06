-- Prove2me | Theorems.hex_28.hex_e2.Thm_WeilConjectures_TraceFormula_Univ_LevelModelU_exists_cmp
-- name    : WeilConjectures.TraceFormula.Univ.LevelModelU.exists_cmp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:42:41.577418+00:00
-- url     : https://prove2.me/theorems/28e288f0-84ff-5610-9288-6df74827cb94
-- title:
--   Comparison of free models of two successive levels
-- statement:
--   Let $\ell$ be a prime and $\nu\ge 0$. Let $P$ be a free model of a complex $L$ over $\mathbb Z/\ell^{\nu+1}$ and $P_1$ a free model of a bounded flat complex $L_1$ over $\mathbb Z/\ell^{\nu+2}$, both zero beyond $N$, and $\rho:L_1\to L$ a reduction morphism, surjective with kernel $\ell^{\nu+1}L_1$. Then the reduction of $P_1$ modulo $\ell^{\nu+1}$ is homotopy equivalent to $P$, compatibly up to homotopy with the maps to $L$.
-- source:
--   SGA 4½, Rapport sur la formule des traces, 4.11 (bounded complexes of finite free ℤ/ℓ^{ν+1}-modules). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_5d.hex_a0.Def_WeilConjectures_TraceFormula_CorollaryLamAlg
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes
import Definitions.hex_06.hex_63.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy1
import Definitions.hex_b6.hex_f7.Def_WeilConjectures_TraceFormula_ModuleComplexesHeavy2

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Matrix
open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model WeilConjectures.TraceFormula.Minimal WeilConjectures.TraceFormula.Lam
universe u w

theorem WeilConjectures.TraceFormula.Univ.LevelModelU.exists_cmp {ℓ : ℕ} {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ} {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))} [∀ i, Module.Flat (ZMod (ℓ ^ (ν + 1 + 1))) (L₁.X i)]
    (P : LevelModelU L N) (P₁ : LevelModelU L₁ N)
    {ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i} (hρ : Cx.IsChain L₁ L ρ)
    (hs : ∀ i, Function.Surjective (ρ i))
    (hk : ∀ i x, ρ i x = 0 → ∃ y, x = ((ℓ : ZMod (ℓ ^ (ν + 1 + 1))) ^ (ν + 1)) • y)
    (hL₁ : ∃ M, ∀ i, M < i → Subsingleton (L₁.X i)) :
    ∃ K : HEquiv (P₁.C.map (redZ (ℓ := ℓ) ν)) P.C,
      Cx.Htp (P₁.C.map (redZ (ℓ := ℓ) ν)).toCx L
        (fun i ↦ (P.u i).comp (lin (C := P₁.C.map (redZ (ℓ := ℓ) ν)) (D := P.C) K.f i))
        (P₁.ut ρ) := by sorry
