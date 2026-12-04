-- Prove2me | solution 1 for GlobalTheory.ArcBaseChange.genRelR_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:02.115099+00:00
-- url     : https://prove2.me/submissions/388aa45d-9090-4971-9432-c298e5f7bc10

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_76.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DescentPowerIsoEndomorphismAbelianPartUniformiza
import Definitions.hex_c2.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorsThetaSectionArcWitnessBaseChange
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_0d.hex_8f.Thm_GlobalTheory_ConstGrp_pmaps_of_genRelR
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_3a.hex_0d.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pullGen__cb55ef02cb78
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_3c.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRelR_iff
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcBaseChange
variable {B B' B₀ B₀' : Scheme.{0}} {M : LB B} {M' : LB B'} {M₀ : LB B₀} {M₀' : LB B₀'}
  {φ : B ⟶ B₀} {φ' : B' ⟶ B₀'} {Φ : B' ⟶ B} {π : B₀' ⟶ B₀}
variable {w : LB.Iso M (M₀.pull φ)} {wD : LB.Iso M' (M.pull Φ)} {wp : LB.Iso M₀' (M₀.pull π)}
  {w' : LB.Iso M' (M₀'.pull φ')}
namespace GlobalTheory.ArcBaseChange
theorem _root_.solution (hs : φ' ≫ π = Φ ≫ φ) (S : Sq w wD wp w') (hw : w.IsGen) (hM : M.IsLB) (hM₀ : M₀.IsLB)
    {K : Type} [Fintype K] {ε : K → ℤ} {T T' N N' : Scheme.{0}} {o : K → (T ⟶ B)} {o' : K → (T' ⟶ B')}
    {g : K → (N ⟶ B₀)} {g' : K → (N' ⟶ B₀')} {t : LB.Gen (LB.LinComb M o ε)} {t' : LB.Gen (LB.LinComb M' o' ε)}
    {ν : LB.Gen (LB.LinComb M₀ g ε)} {ν' : LB.Gen (LB.LinComb M₀' g' ε)} (ht : t.IsGen) (hν : ν.IsGen)
    {h : T' ⟶ T} {d : N' ⟶ N} (ho : ∀ k, o' k ≫ Φ = h ≫ o k)
    (Ht : PMaps wD o' o ε t' t h) (Hν : PMaps wp g' g ε ν' ν d)
    {A A' : Type} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A'] {q : Sp A' ⟶ Sp A}
    {v : Sp A ⟶ T} {v' : Sp A' ⟶ T'} {κ : Sp A ⟶ N} {κ' : Sp A' ⟶ N'} (hv : v' ≫ h = q ≫ v) (hκ : κ' ≫ d = q ≫ κ)
    (hp : ∀ k, (v' ≫ o' k) ≫ φ' = κ' ≫ g' k)
    (H : GenRelR w (LB.pullGen _ _ _ t v) (LB.pullGen _ _ _ ν κ)) :
    GenRelR w' (LB.pullGen _ _ _ t' v') (LB.pullGen _ _ _ ν' κ') := by
  have P := ConstGrp.pmaps_of_genRelR ((isGen_iff w).1 hw) hM hM₀ (DVR.pullGen_isGen _ _ _ _ ht v)
    (DVR.pullGen_isGen _ _ _ _ hν κ) H
  refine (genRelR_iff w' _ _).2 ⟨hp, fun j j₀ h₀ h₁ => congrArg Units.val ?_⟩
  set z := cpt A'
  choose i hi using fun k => exists_chart hM (Φ ((v' ≫ o' k) z))
  choose p hp' using fun k => exists_chart hM₀ (φ (Φ ((v' ≫ o' k) z)))
  have c₁ : ∀ k, (v' ≫ o' k) ≫ Φ = q ≫ v ≫ o k := fun k => by
    rw [Category.assoc, ho, ← Category.assoc, hv, Category.assoc]
  have c₂ : ∀ k, (v ≫ o k) (q z) = Φ ((v' ≫ o' k) z) := fun k => congrArg (fun f => f z) (c₁ k).symm
  have c₃ : ∀ k, g' k (κ' z) = φ' ((v' ≫ o' k) z) := fun k => congrArg (fun f => f z) (hp k).symm
  have c₄ : ∀ y, π (φ' y) = φ (Φ y) := fun y => congrArg (fun f => f y) hs
  have e₁ := Hν _ κ' z p j₀ (fun k => by rw [c₃, c₄]; exact hp' k) (fun k => by rw [c₃]; exact h₀ k)
  have e₂ := P _ q z p i (fun k => by rw [c₂]; exact hp' k) (fun k => by rw [c₂]; exact hi k)
  have e₃ := Ht _ v' z i j hi h₁
  rw [Category.comp_id, gm_pullGen', gm_pullGen', ← hκ, e₁, ← hv, e₃, ← _root_.mul_assoc,
    ← Finset.prod_mul_distrib] at e₂
  have e₄ : ∀ k, gw w (q ≫ v ≫ o k) z (p k) (i k) ^ ε k * gw wD (v' ≫ o' k) z (i k) (j k) ^ ε k =
      gw wp (κ' ≫ g' k) z (p k) (j₀ k) ^ ε k * gw w' (v' ≫ o' k) z (j₀ k) (j k) ^ ε k := fun k => by
    rw [← mul_zpow, ← mul_zpow, ← c₁, ← hp, S _ (v' ≫ o' k) z _ _ _ _ (hp' k) (hi k) (h₀ k) (h₁ k)]
  rw [Finset.prod_congr rfl fun k _ => e₄ k, Finset.prod_mul_distrib, _root_.mul_assoc] at e₂
  rw [gm_pullGen', gm_pullGen', Category.id_comp, Category.id_comp]
  exact (mul_left_cancel e₂).symm
end GlobalTheory.ArcBaseChange
