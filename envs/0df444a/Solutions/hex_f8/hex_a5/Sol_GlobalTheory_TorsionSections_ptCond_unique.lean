-- Prove2me | solution 1 for GlobalTheory.TorsionSections.ptCond_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:33:07.596128+00:00
-- url     : https://prove2.me/submissions/a1d5662a-b61e-4461-a465-b0d4224eec15

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_29.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenOfIsLocallyNoetherian
import Definitions.hex_f4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelCoverField
import Definitions.hex_e6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTorsionSectionsOfRoot
import Theorems.hex_7a.hex_40.Thm_GlobalTheory_TorsionSections_zpow_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_70.hex_3b.Thm_GlobalTheory_tateIso_ev_eq_iff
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.TorsionSections
open GlobalTheory.LevCover
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {pr : ℕ → Q → Q → kˣ → Prop}
variable (I : TateIso D k Q act pr) {M : ℕ} (hM : 0 < M) {w : kˣ} (hw : IsPrimitiveRoot w M) {e f t : 𝓞 E}
  (ht : e * (1 - e) = M * t) (hf : ∀ x c, D.EF x (f • c) = D.EF ((1 - e) • x) c) {J : Type} {rep : J → D.La}
  (hrep : ∀ a, ∃ j d, a = rep j + M • d)
include hM hw hf hrep
namespace GlobalTheory.TorsionSections
theorem _root_.solution (hu : ∀ x y c c', pr M x y c → pr M x y c' → c = c') {a b : D.La} {y y' : Q}
    (h : PtCond I M w e f rep a b y) (h' : PtCond I M w e f rep a b y') : y = y' := by
  obtain ⟨x, rfl⟩ := (I.onto M hM y).1 h.1
  obtain ⟨x', rfl⟩ := (I.onto M hM y').1 h'.1
  obtain ⟨c, hc⟩ := (tateIso_ev_eq_iff I hM _ _).1
    ((I.lin M e x).trans (h.2.1.trans (h'.2.1.symm.trans (I.lin M e x').symm)))
  have h1 : ∀ z, (M : ℤ) ∣ D.EF ((1 - e) • (x - x')) z := fun z => by
    obtain ⟨j, d, rfl⟩ := hrep z
    have h2 := (zpow_congr (I.ζ_prim M hM)).1 ((hu _ _ _ _ (I.isom M hM x _) (h.2.2 j)).trans
      (hu _ _ _ _ (h'.2.2 j) (I.isom M hM x' _)))
    rw [hf, hf, ← LinearMap.sub_apply, ← map_sub, ← smul_sub] at h2
    rw [map_add, map_nsmul, nsmul_eq_mul]
    exact dvd_add h2 (dvd_mul_right _ _)
  choose g hg using h1
  have hM' : (M : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  let φ : D.La →ₗ[ℤ] ℤ := AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' g fun z z' =>
    mul_left_cancel₀ hM' (by rw [mul_add, ← hg, ← hg, ← hg, map_add]))
  obtain ⟨c', hc'⟩ := D.unimod.2 φ
  have h3 : (1 - e) • (x - x') = M • c' := D.unimod.1 (LinearMap.ext fun z => by
    rw [hg, map_nsmul, hc', LinearMap.smul_apply, nsmul_eq_mul]
    rfl)
  rw [tateIso_ev_eq_iff I hM]
  refine ⟨c + c', ?_⟩
  rw [smul_add, ← hc, ← h3]
  module
end GlobalTheory.TorsionSections
