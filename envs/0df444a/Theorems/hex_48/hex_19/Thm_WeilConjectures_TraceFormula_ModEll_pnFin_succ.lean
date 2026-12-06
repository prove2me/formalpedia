-- Prove2me | Theorems.hex_48.hex_19.Thm_WeilConjectures_TraceFormula_ModEll_pnFin_succ
-- name    : WeilConjectures.TraceFormula.ModEll.pnFin_succ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:44:19.032819+00:00
-- url     : https://prove2.me/theorems/4819bdd4-933e-5882-a774-427965890493
-- title:
--   Inductive step for finiteness of étale cohomology of constructible sheaves on projective space
-- statement:
--   Assume `RadicialPushforwardHyp`, `RqConstrHyp ℓ` and `RqVanishHyp ℓ` (constructibility, and vanishing above degree $2$, of $R^bp_{1*}$ for $p_1:\mathbb P^N\times\mathbb P^1\to\mathbb P^N$ on sheaves killed by $\ell$). Let $\Omega$ be an algebraically closed field with $\ell\ne 0$ in $\Omega$, and $N\ge 0$. If $H^i(\mathbb P^N_\Omega,G)$ is finite for every $i$ and every constructible torsion sheaf $G$ on $\mathbb P^N_\Omega$ killed by $\ell$, then the same holds on $\mathbb P^{N+1}_\Omega$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XIV, 1.7, 1.9 and 1.10 (injection into the pushforward along a finite surjective morphism, Leray spectral sequence, induction on the dimension). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_ac.hex_32.Def_FiniteFields_Etale_ConstructibleSerre
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_2f.hex_a7.Def_WeilConjectures_P1Proper_HigherDirectImageExactness
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_c7.hex_03.Def_WeilConjectures_TraceFormula_FinitenessFiniteGeneric
import Definitions.hex_5c.hex_70.Def_WeilConjectures_TraceFormula_ProjMu
import Definitions.hex_f8.hex_39.Def_WeilConjectures_TraceFormula_ProjMuFiniteHeavy2
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

set_option autoImplicit false
open WeilConjectures.TraceFormula.ModEll
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

theorem WeilConjectures.TraceFormula.ModEll.pnFin_succ {ℓ : ℕ} (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0) (N : ℕ)
    (hN : ∀ G : SmallEtaleAbelianSheaf (PS Ω N), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ i : ℕ, Finite (G.H i)) :
    ∀ i : ℕ, ∀ G : SmallEtaleAbelianSheaf (PS Ω (N + 1)), IsConstructibleTorsion G →
      ℓ • 𝟙 G = 0 → Finite (G.H i) := by sorry
