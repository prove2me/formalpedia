-- Prove2me | solution 1 for GlobalTheory.KeyBasis.via_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:39:04.634269+00:00
-- url     : https://prove2.me/submissions/5a9996dc-bc59-48a1-be1c-78f73f3ba4d5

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
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecOfCompatible
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KeyBasis
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw (pw isLB_pw)
open GlobalTheory.SectionLimit
variable {X Y Z : Scheme.{0}} {L : LB X} {M : LB Y} {C : Type} [CommRing C] {n N : ℕ}
namespace GlobalTheory.KeyBasis
theorem _root_.solution {φ : Y ⟶ X} {w : LB.Iso M (L.pull φ)} {a' : ∀ i, Γ(Y, M.U i)} {a : ∀ j, Γ(X, L.U j)}
    (h : KeyVia.Via w n a' a) (r : Z ⟶ Y) (z : Z) {j : L.ι} {i : M.ι} (hj : φ (r z) ∈ L.U j) (hi : r z ∈ M.U i) :
    gs (r ≫ φ) z (L.U j) (a j) = (gw w r z j i ^ n).val * gs r z (M.U i) (a' i) := by
  have hm : r z ∈ (L.pull φ).U (fun _ => j) ⊓ M.U i := ⟨mem_pull.2 hj, hi⟩
  have le : (L.pull φ).U (fun _ => j) ⊓ M.U i ≤ φ ⁻¹ᵁ L.U j := inf_le_left.trans (KeyVia.chart_le fun _ => j)
  refine (gs_appLE φ _ _ le r z hm _).symm.trans ((congrArg (gs r z _) (h (fun _ => j) i le)).trans
    ((gs_mul r z _ hm _ _).trans (congrArg₂ (· * ·) ?_ (gs_res r z _ hm _))))
  let v : Γ(Y, (L.pull φ).U (fun _ => j) ⊓ M.U i)ˣ := w.s (fun _ => j, i)
  exact (congrArg (gs r z _) (Units.val_pow_eq_pow_val v n).symm).trans
    ((gs_unit r z _ hm _).trans (congrArg Units.val (map_pow _ _ _)))
end GlobalTheory.KeyBasis
