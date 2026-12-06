-- Prove2me | Theorems.hex_3a.hex_e5.Thm_WeilConjectures_CurveTrace_Godement_Normalized_sectionsExtCohomologyEquiv_coefficient
-- name    : WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_coefficient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T16:24:50.221737+00:00
-- url     : https://prove2.me/theorems/3ae56582-7a87-5636-8e45-5be1005bd707
-- title:
--   The identification of Godement cohomology with étale cohomology is natural in the coefficient sheaf
-- statement:
--   Let $X$ be a scheme and $a:A\to B$ a morphism of abelian sheaves on the small étale site of $X$. For every $q\ge0$, the identification of the degree $q$ cohomology of the global sections of the normalized Godement resolution with $H^q(X,-)$ commutes with the maps induced by $a$: the map on Godement cohomology induced by $a$, followed by the identification for $B$, equals the identification for $A$ followed by $H^q(X,a)$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: the Godement resolution, functorial in the sheaf, is a resolution by acyclic sheaves, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution computes cohomology, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_8a.hex_03.Def_WeilConjectures_CurveTrace_CocycleSingleFunctorTerms
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_27.hex_97.Def_WeilConjectures_CurveTrace_PerfectGodementExtCoefficientSquare
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_6b.hex_9a.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyAcyclic
import Definitions.hex_1e.hex_d3.Def_WeilConjectures_CurveTrace_PerfectHomSinglePostcomp
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement.Normalized
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.Normalized.sectionsExtCohomologyEquiv_coefficient (X : Scheme.{0}) {A B : SmallEtaleAbelianSheaf X} (a : A ⟶ B) (q : ℕ)
    (v : (sections X A).homology (q : ℤ)) :
    sectionsExtCohomologyEquiv X B q
        (HomologicalComplex.homologyMap
          (CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (plusCoefficientMap X a)).hom
          (q : ℤ) v) =
      Sheaf.H.map a q (sectionsExtCohomologyEquiv X A q v) := by sorry
