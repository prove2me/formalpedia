-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.wv_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:56:00.42525+00:00
-- url     : https://prove2.me/submissions/b63415ad-235f-4353-93cf-c6143bde75d7

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
import Theorems.hex_51.hex_3a.Thm_GlobalTheory_ZJ_TestNorm_wg_trans
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_06.hex_19.Thm_GlobalTheory_ZJ_TestNorm_un_integral
import Theorems.hex_3f.hex_a2.Thm_GlobalTheory_ZJ_TestNorm_un_pos
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}
namespace GlobalTheory.ZJ.TestNorm
theorem _root_.solution {w : LB.Iso (L.pull φ) (M.pull j)} (hw : w.IsGen) {c : Sp (OO p) ⟶ H}
    {q : Sp (PadicAlgCl p) ⟶ HK} (h : q ≫ j = gPt p ≫ c) {a a' : M.ι} {b b' : L.ι} (ha : c (cPt p) ∈ M.U a)
    (ha' : c (cPt p) ∈ M.U a') (hb : (q ≫ φ) (z₀ p) ∈ L.U b) (hb' : (q ≫ φ) (z₀ p) ∈ L.U b') :
    un p (gm (q ≫ φ) (z₀ p) _ (L.g b b')) * wv w q a b = wv w q a' b' := by
  have m : ∀ {a}, c (cPt p) ∈ M.U a → j (q (z₀ p)) ∈ M.U a := fun {a} ha => by
    show (q ≫ j) _ ∈ M.U a
    rw [h]
    exact gen_mem c ha
  rw [wv, wg_trans hw q _ (m ha) (m ha') hb hb', map_mul, map_mul, map_inv, h,
    un_integral c (U := M.U a ⊓ M.U a') ⟨ha, ha'⟩, _root_.one_mul, mul_inv_cancel_left₀ (un_pos _).ne']
  rfl
end GlobalTheory.ZJ.TestNorm
