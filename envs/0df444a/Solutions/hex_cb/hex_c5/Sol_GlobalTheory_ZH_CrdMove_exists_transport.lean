-- Prove2me | solution 1 for GlobalTheory.ZH.CrdMove.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:09:59.233202+00:00
-- url     : https://prove2.me/submissions/2ee88513-aea1-4570-a5f8-c9bbb80ae3b0

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Theorems.hex_2a.hex_31.Thm_GlobalTheory_ZH_CrdMove_crd_secOfIso
import Theorems.hex_ea.hex_37.Thm_GlobalTheory_ZH_CrdMove_crd_pullPow
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_isGen
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
namespace GlobalTheory.ZH.CrdMove
theorem _root_.solution {L : LB X} {M : LB X'} (hL : L.IsLB) (hM : M.IsLB)
    (g : Y ⟶ X) (gi : X ⟶ Y) (e₁ : gi ≫ g = 𝟙 X) (e₂ : g ≫ gi = 𝟙 Y) (p : Y ⟶ X')
    (H : LBIso (L.pull g) (M.pull p)) (k : ℕ) (t : I → (lbPow L k).Sec) :
    ∃ s : I → (LB.LinComb M (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ))).Sec,
      ∀ (R : Type) [CommRing R] [IsLocalRing R] (x : Sp R ⟶ Y) (v : I → R), Crd _ s x v →
        Crd (lbPow L k) t (x ≫ g) v := by
  obtain ⟨w', hw'⟩ := LBIso.symm H
  obtain ⟨u, hu⟩ := H
  have hA : (LB.LinComb M (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ))).IsLB := linComb_isLB M hM _ _
  have hC : (LB.LinComb (L.pull g) (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ))).IsLB :=
    linComb_isLB _ (pull_isLB hL g) _ _
  have hD : (LB.LinComb (M.pull p) (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ))).IsLB :=
    linComb_isLB _ (pull_isLB hM p) _ _
  have hB : (LB.LinComb L (K := Fin 1) (fun _ => g) (fun _ => (k : ℤ))).IsLB := linComb_isLB L hL _ _
  have h1 : LBIso (LB.LinComb (L.pull g) (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ)))
      (LB.LinComb M (K := Fin 1) (fun _ => 𝟙 Y ≫ p) (fun _ => (k : ℤ))) :=
    iso_linComb ((isGen_iff u).1 hu) _ _
  have h2 : LBIso (LB.LinComb (M.pull p) (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ)))
      (LB.LinComb L (K := Fin 1) (fun _ => 𝟙 Y ≫ g) (fun _ => (k : ℤ))) :=
    iso_linComb ((isGen_iff w').1 hw') _ _
  have h3 : LBIso (LB.LinComb (L.pull g) (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ)))
      (LB.LinComb (M.pull p) (K := Fin 1) (fun _ => 𝟙 Y) (fun _ => (k : ℤ))) :=
    ⟨LB.linCombIso u _ _, DVR.linCombIso_isGen u hu _ _⟩
  simp only [Category.id_comp] at h1 h2
  obtain ⟨w, hw⟩ := LBIso.trans hA hC hB (LBIso.symm h1) (LBIso.trans hC hD hB h3 h2)
  exact ⟨fun i => secOfIso (pullPow g (t i)) hw hA hB, fun R _ _ x v h =>
    crd_pullPow g t (crd_secOfIso hw hA hB (fun i => pullPow g (t i)) h)⟩
end GlobalTheory.ZH.CrdMove
