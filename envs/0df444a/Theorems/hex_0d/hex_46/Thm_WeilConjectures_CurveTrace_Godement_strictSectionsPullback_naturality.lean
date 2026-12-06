-- Prove2me | Theorems.hex_0d.hex_46.Thm_WeilConjectures_CurveTrace_Godement_strictSectionsPullback_naturality
-- name    : WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:16:04.968321+00:00
-- url     : https://prove2.me/theorems/0d46a263-467d-5152-88bd-8d03d9085bba
-- title:
--   Naturality of the strict pullback of Godement section complexes along an isomorphism
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $u:F\to H$ a morphism of abelian sheaves on the small étale site of $Y$. The strict pullback maps $\Gamma(Y,G^\bullet(-))\to\Gamma(X,G^\bullet(f^*(-)))$ between the section complexes of the normalized Godement resolutions commute with the maps induced by $u$ and by $f^*u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, 3.4 (Godement resolution) (naturality of the resolution in the sheaf and along isomorphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] {F H : SmallEtaleAbelianSheaf Y} (u : F ⟶ H) :
    CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (Normalized.plusCoefficientMap Y u) ≫
        strictSectionsPullback f H =
      strictSectionsPullback f F ≫ CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
        (Normalized.plusCoefficientMap X ((smallEtalePullback f).map u)) := by sorry
