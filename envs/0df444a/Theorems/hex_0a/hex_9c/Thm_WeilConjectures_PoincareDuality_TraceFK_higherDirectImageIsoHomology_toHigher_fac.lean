-- Prove2me | Theorems.hex_0a.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_higherDirectImageIsoHomology_toHigher_fac
-- name    : WeilConjectures.PoincareDuality.TraceFK.higherDirectImageIsoHomology_toHigher_fac
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:15.437957+00:00
-- url     : https://prove2.me/theorems/0a9c60ec-08f0-5a11-b8a6-0d17f30fb12b
-- title:
--   Higher direct images computed from an injective resolution
-- statement:
--   For $f:P\to S$, an abelian sheaf $F$ with injective resolution $R$ and $n\in\mathbb N$, the identification $R^{n+1}f_*F\simeq$ (homology of $f_*R$) composed with the map from relative cohomology is the canonical map from relative cohomology to homology.
-- source:
--   SGA 4, Exp. XVII, 5.1.2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_37.hex_bc.Def_WeilConjectures_Etale_HigherDirectImage
import Definitions.hex_05.hex_93.Def_WeilConjectures_Etale_HigherDirectImageDerived
import Definitions.hex_f9.hex_ae.Def_WeilConjectures_Etale_RelativeAcyclicity
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

open WeilConjectures
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

theorem WeilConjectures.PoincareDuality.TraceFK.higherDirectImageIsoHomology_toHigher_fac
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) (n : ℕ) :
    toHigherDirectImage f (n + 1) F ≫
      (higherDirectImageIsoHomology f R n).hom.hom =
    relHToHomology (smallEtaleSiteTopology S) (smallEtaleBaseChange f) R n := by sorry
