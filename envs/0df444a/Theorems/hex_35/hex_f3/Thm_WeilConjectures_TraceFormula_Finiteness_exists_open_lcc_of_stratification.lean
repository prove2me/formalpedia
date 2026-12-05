-- Prove2me | Theorems.hex_35.hex_f3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_open_lcc_of_stratification
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_open_lcc_of_stratification
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:57:17.907071+00:00
-- url     : https://prove2.me/theorems/35f32dd8-f266-50e6-88c7-1f1a97b01cff
-- title:
--   A sheaf finite locally constant on the strata of a stratification is so on a nonempty open
-- statement:
--   Let $X$ be an integral scheme and $G$ an abelian étale sheaf whose restrictions to the strata of a constructible étale stratification of $X$ are finite locally constant. Then $G$ is finite locally constant on some nonempty open of $X$.
-- source:
--   Auxiliary lemma of this formalization (étale sheaves, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_e4.hex_eb.Def_FiniteFields_Etale_FiniteConstantExtension
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_31.hex_d8.Def_FiniteFields_Etale_Stratification

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_open_lcc_of_stratification {X : Scheme.{u}} [IsIntegral X]
    {G : SmallEtaleAbelianSheaf X} (S : ConstructibleEtaleStratification X)
    (hS : ∀ i, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj G)) :
    ∃ O : X.Opens, (O : Set X).Nonempty ∧
      IsFiniteLocallyConstant ((smallEtalePullback O.ι).obj G) := by sorry
