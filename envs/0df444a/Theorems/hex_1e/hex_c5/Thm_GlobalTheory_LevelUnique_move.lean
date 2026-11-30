-- Prove2me | Theorems.hex_1e.hex_c5.Thm_GlobalTheory_LevelUnique_move
-- name    : GlobalTheory.LevelUnique.move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:43.281301+00:00
-- url     : https://prove2.me/theorems/1ec5376d-2f12-5640-8211-885d414b0e7c
-- title:
--   Level Unique: move
-- statement:
--   The Level Unique construction uses the move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L101-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L101-L127

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar

theorem GlobalTheory.LevelUnique.move {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {g : X' ⟶ X} (hL : L.IsLB) (hL' : L'.IsLB)
    (w : LB.Iso L' (L.pull g)) (hw : w.IsGen) (π : Y' ⟶ X') (q : Y ⟶ X) (h : Y' ⟶ Y) (h' : Y ⟶ Y')
    (hψ : π ≫ g = h ≫ q) (hh : h ≫ h' = 𝟙 _) (hh' : h' ≫ h = 𝟙 _) (m : ℤ) :
    (∀ t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => m)),
      ∃ a : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => π) (fun _ => m)),
        ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) J J', Good L z J → Good L' z J' →
          sval t (r ≫ h) z J = (ConstFam.wVal w z J J' (r ≫ π) ^ m).val * sval a r z J') ∧
    (∀ a : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => π) (fun _ => m)),
      ∃ t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => m)),
        ∀ (Z : Scheme.{0}) (r : Z ⟶ Y') (z : Z) J J', Good L z J → Good L' z J' →
          sval t (r ≫ h) z J = (ConstFam.wVal w z J J' (r ≫ π) ^ m).val * sval a r z J') := by sorry
