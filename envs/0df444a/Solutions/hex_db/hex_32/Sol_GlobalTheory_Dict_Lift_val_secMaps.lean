-- Prove2me | solution 1 for GlobalTheory.Dict.Lift.val_secMaps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:16:15.265889+00:00
-- url     : https://prove2.me/submissions/19d62615-3981-4f32-8209-3e7f02876537

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Theorems.hex_f8.hex_77.Thm_GlobalTheory_Dict_Lift_mem_wchart
import Theorems.hex_48.hex_7d.Thm_GlobalTheory_Dict_Lift_val_linCombIso
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift
namespace GlobalTheory.Dict.Lift
theorem _root_.solution {X Y Z : Scheme.{0}} {L : LB X} {L' : LB Y} {φ : Y ⟶ X} (w : LB.Iso L' (L.pull φ)) (q : Z ⟶ Y)
    (s : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q) (fun _ => 1)))
    (t : LB.Sec (LB.LinComb (L.pull φ) (K := Fin 1) (fun _ => q) (fun _ => 1)))
    (hst : Formalism.L2.Pj.SecMaps (LB.linCombIso w (K := Fin 1) (fun _ => q) (fun _ => 1)) s t)
    (x : Sp ℂ ⟶ Z) (a : L.ι) (j : L'.ι) (ha : ⊤ ≤ ((x ≫ q) ≫ φ) ⁻¹ᵁ L.U a) (hj : ⊤ ≤ (x ≫ q) ⁻¹ᵁ L'.U j) :
    valAt' x (LB.wchart (L.pull φ) (fun _ : Fin 1 => q) (fun _ _ => a)) (t.f (fun _ _ => a)) =
      wv w (x ≫ q) a j * valAt' x (LB.wchart L' (fun _ : Fin 1 => q) (fun _ => j)) (s.f (fun _ => j)) := by
  have h1 : ⊤ ≤ x ⁻¹ᵁ LB.wchart (L.pull φ) (fun _ : Fin 1 => q) (fun _ _ => a) :=
    (mem_wchart x _ _ _).2 fun _ => (mem_wchart _ _ _ _).2 fun _ => ha
  have h : ⊤ ≤ x ⁻¹ᵁ (LB.wchart (L.pull φ) (fun _ : Fin 1 => q) (fun _ _ => a) ⊓
      LB.wchart L' (fun _ : Fin 1 => q) (fun _ => j)) :=
    (top_le_preimage_inf _ _ _).2 ⟨h1, (mem_wchart x _ _ _).2 fun _ => hj⟩
  have e := congrArg (valAt' x _) (hst (fun _ _ => a, fun _ => j))
  refine Eq.trans ?_ (e.trans ((valAt'_mul x _ _ _).trans (congrArg₂ (· * ·) ?_ (valAt'_map x _ _ h))))
  · exact (valAt'_map x _ _ h).symm
  · exact val_linCombIso (K := Fin 1) w q x (fun _ => a) j h
end GlobalTheory.Dict.Lift
