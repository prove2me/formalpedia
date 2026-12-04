-- Prove2me | solution 1 for GlobalTheory.ZH.CrdMove.crd_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:41:48.072645+00:00
-- url     : https://prove2.me/submissions/645f164d-a7f2-4589-9ef0-8e9de820866e

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE
import Theorems.hex_92.hex_79.Thm_GlobalTheory_ZH_CrdMove_valR_constHom
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
private lemma valR_rs_eq_valR {R : Type} [CommRing R] (x : Sp R ⟶ Y) {U V : Y.Opens} (hVU : V ≤ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (f : Γ(Y, U)) : valR x V (rs hVU f) = valR x U f := by
  have h' : ⊤ ≤ x ⁻¹ᵁ U := fun p hp => hVU (h hp)
  have k : Y.presheaf.map (homOfLE hVU).op ≫ x.appLE V ⊤ h = x.appLE U ⊤ h' := by
    rw [Scheme.Hom.map_appLE]
  unfold rs
  rw [valR, valR, dif_pos h, dif_pos h', ← k]
  rfl
private lemma valR_mul_lemma_2 {R : Type} [CommRing R] (x : Sp R ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (f g : Γ(Y, U)) : valR x U (f * g) = valR x U f * valR x U g := by
  rw [valR, valR, valR, dif_pos h, dif_pos h, dif_pos h, map_mul, map_mul]
end GlobalTheory.ZH.CrdMove
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
namespace GlobalTheory.ZH.CrdMove
theorem _root_.solution {V K : Type} [CommRing V] [CommRing K] {L : LB X} {T : Type} [Fintype T] {φ : T → (X' ⟶ X)}
    {φ' : T → (Y ⟶ X)} {ε : T → ℤ} {π : X' ⟶ Sp V} {π' : Y ⟶ Sp K} {f : V →+* K} {p : Y ⟶ X'}
    (hp : p ≫ π = π' ≫ spMap f) (hφ : ∀ k, φ' k = p ≫ φ k) {J : Type} [Fintype J]
    (σ : J → SecOver π (LB.LinComb L φ ε)) (s : I → SecOver π' (LB.LinComb L φ' ε)) (a : I → J → K)
    (hs : ∀ i, s i = ∑ j, a i j • pullOver L ε hp hφ (σ j)) (x : Sp R ⟶ Y) (ψ : K →+* R) (hx : x ≫ π' = spMap ψ)
    {w : J → R} (h : Crd (LB.LinComb L φ ε) σ (x ≫ p) w) :
    Crd (LB.LinComb L φ' ε) s x (fun i => ∑ j, ψ (a i j) * w j) := by
  obtain ⟨l, c, hl, hw⟩ := h
  have hl' : ⊤ ≤ x ⁻¹ᵁ (LB.LinComb L φ' ε).U l := fun q _ => (wchart_eq hφ l).ge (hl trivial)
  refine ⟨l, c, hl', fun i => ?_⟩
  have hpull : ∀ j, valR x ((LB.LinComb L φ' ε).U l) (LB.Sec.f (pullOver L ε hp hφ (σ j)) l) =
      valR (x ≫ p) ((LB.LinComb L φ ε).U l) (LB.Sec.f (σ j) l) := by
    intro j
    refine (valR_rs_eq_valR x (wchart_eq hφ l).le hl' ((p.app _).hom (LB.Sec.f (σ j) l))).trans ?_
    rw [Scheme.Hom.app_eq_appLE]
    exact valR_appLE x p _ _ le_rfl (fun q _ => hl trivial) _
  have hconst : ∀ k : K, valR x ((LB.LinComb L φ' ε).U l) (constHom π' _ k) = ψ k := by
    intro k
    rw [← valR_constHom π' x ψ hx _ hl' k]
    unfold valHom
    rw [valR, dif_pos hl']
    rfl
  have hsum : (LB.Sec.f (s i) l : Γ(Y, (LB.LinComb L φ' ε).U l)) =
      ∑ j, constHom π' _ (a i j) * LB.Sec.f (pullOver L ε hp hφ (σ j)) l := by
    rw [hs i]
    show chartLin π' _ l (∑ j, a i j • pullOver L ε hp hφ (σ j)) = _
    rw [map_sum]
    simp only [map_smul, Algebra.smul_def]
    rfl
  have hadd : ∀ f : J → Γ(Y, (LB.LinComb L φ' ε).U l),
      valR x ((LB.LinComb L φ' ε).U l) (∑ j, f j) = ∑ j, valR x ((LB.LinComb L φ' ε).U l) (f j) := by
    intro f
    simp only [valR, dif_pos hl', map_sum]
  show ∑ j, ψ (a i j) * w j = (c : R) * valR x _ (LB.Sec.f (s i) l)
  rw [hsum, hadd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [valR_mul_lemma_2 x _ hl', hconst, hpull, hw j]
  ring
end GlobalTheory.ZH.CrdMove
