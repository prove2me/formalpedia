-- Prove2me | Theorems.hex_07.hex_5d.Thm_GlobalTheory_SimilBaseChange_row_move
-- name    : GlobalTheory.SimilBaseChange.row_move
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:58:42.700701+00:00
-- url     : https://prove2.me/theorems/075d4db9-6a77-51b2-824c-c01630178d34
-- title:
--   Simil Base Change: row move
-- statement:
--   The Simil Base Change construction uses the row move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/CmpValBaseChangeSimilitude.lean#L134-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/CmpValBaseChangeSimilitude.lean#L134-L185

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_4a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOrigin
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimilitudeIsoThetaProductBaseChange
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitude
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.SimilBaseChange
variable {R : Type} [CommRing R]

theorem GlobalTheory.SimilBaseChange.row_move {R' : Type} [CommRing R'] {x : KeyIn R} {x' : KeyIn R'} {f : R →+* R'} {φ u} {m N : ℕ}
    {al : Matrix (Fin 4) (Fin 4) ℤ} {b : Fin N → RR x m} {b' : Fin N → RR x' m} {ξ : Fin 4 → Pt x} {ξ' : Fin 4 → Pt x'}
    {w : LB.Gen (LB.LinComb x.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x al r (ξ r)).left)
      (fun c => (Out.powPr x.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ))))}
    {w' : LB.Gen (LB.LinComb x'.P.L (K := Fin 4 ⊕ Fin 4) (Sum.elim (fun r => (alMap x' al r (ξ' r)).left)
      (fun c => (Out.powPr x'.P.A c).left)) (Sum.elim (fun _ => 1) (fun _ => -(m : ℤ))))}
    (q : (Fin 4 → Fin N) → R) (hth : KeyVia.Via u 1 x'.th.f x.th.f) (hb : ∀ k, SecVia x' x φ u (b' k) (b k))
    {ψ : (Out.powObj x'.P.A 4).left ⟶ (Out.powObj x.P.A 4).left}
    (hψ : ψ ≫ (Out.powObj x.P.A 4).hom = (Out.powObj x'.P.A 4).hom ≫ spMap f)
    (hc : ∀ c : Fin 4, (Out.powPr x'.P.A c).left ≫ φ = ψ ≫ (Out.powPr x.P.A c).left)
    (ha : ∀ r, (alMap x' al r (ξ' r)).left ≫ φ = ψ ≫ (alMap x al r (ξ r)).left)
    (P : PMaps u _ _ _ w' w ψ)
    (H : ∀ (y : (Out.powObj x.P.A 4).left) J, Good x.P.L y J →
      ∏ r, gs (alMap x al r (ξ r)).left y _ (x.th.f (J (alMap x al r (ξ r)).left)) =
        (val w (𝟙 _) y J).val * ∑ I' : Fin 4 → Fin N, gs (𝟙 _) y ⊤ (cst (Out.powObj x.P.A 4).hom ⊤ (q I')) *
          ∏ c, gs (Out.powPr x.P.A c).left y (x.P.L.U (J (Out.powPr x.P.A c).left))
            ((b (I' c)).f (J (Out.powPr x.P.A c).left)))
    (z : (Out.powObj x'.P.A 4).left) (J') (hJ' : Good x'.P.L z J') :
    ∏ r, gs (alMap x' al r (ξ' r)).left z _ (x'.th.f (J' (alMap x' al r (ξ' r)).left)) =
      (val w' (𝟙 _) z J').val * ∑ I' : Fin 4 → Fin N, gs (𝟙 _) z ⊤ (cst (Out.powObj x'.P.A 4).hom ⊤ (f (q I'))) *
        ∏ c, gs (Out.powPr x'.P.A c).left z (x'.P.L.U (J' (Out.powPr x'.P.A c).left))
          ((b' (I' c)).f (J' (Out.powPr x'.P.A c).left)) := by sorry
