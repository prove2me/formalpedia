-- Prove2me | Theorems.hex_1f.hex_b7.Thm_WeilConjectures_CurveTrace_Godement_strictSectionsPullback_naturality_right
-- name    : WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality_right
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:08:37.855216+00:00
-- url     : https://prove2.me/theorems/1fb78d2c-219a-5aa0-928a-5436d3e4eb45
-- title:
--   Naturality of the strict section pullback: right half of the square
-- statement:
--   Let $f:X\to Y$ be an isomorphism of schemes and $u:F\to H$ a morphism of abelian sheaves on the small étale site of $Y$. The extension isomorphism of the section complex of $F$ followed by the extension of the pullback of sections along $f$ composed with the map induced by $f^*u$ equals, after composition with the extension isomorphism of the section complex of $f^*H$, the strict pullback along $f$ followed by the map induced by $f^*u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, 3.4 (Godement resolution) (naturality of the resolution in the sheaf and along isomorphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ff.hex_02.Def_WeilConjectures_CurveTrace_ExtendFunctor
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_e4.hex_7f.Def_WeilConjectures_CurveTrace_ExtendPullbackMapCompIso
import Definitions.hex_80.hex_b3.Def_WeilConjectures_CurveTrace_ExtendPullbackMapNaturality
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

set_option autoImplicit false
open WeilConjectures.CurveTrace.Godement
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Godement.strictSectionsPullback_naturality_right {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] {F H : SmallEtaleAbelianSheaf Y} (u : F ⟶ H) :
    (mapExtendIso (CompactSupportModel.sectionsFunctor (X := Y)) (Normalized.complex Y F)).hom ≫
        extendMap (natSectionsPullback f F ≫
          (Normalized.natSectionsFunctor X).map ((smallEtalePullback f).map u))
          ComplexShape.embeddingUpNat =
      ((strictSectionsPullback f F).hom ≫
        ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map (extendMap ((Normalized.complexFunctor X).map ((smallEtalePullback f).map u)) ComplexShape.embeddingUpNat)) ≫ (mapExtendIso (CompactSupportModel.sectionsFunctor (X := X)) (Normalized.complex X ((smallEtalePullback f).obj H))).hom := by sorry
