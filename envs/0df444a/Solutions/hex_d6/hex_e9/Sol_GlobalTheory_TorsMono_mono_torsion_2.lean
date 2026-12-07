-- Prove2me | solution 2 for GlobalTheory.TorsMono.mono_torsion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:11.281025+00:00
-- url     : https://prove2.me/submissions/57677c3b-3463-45e4-966a-17087d97af55

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtOfIsFinite
import Theorems.hex_eb.hex_41.Thm_GlobalTheory_TorsMono_hom_ext_of_isFinite
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_da.hex_5d.Thm_GlobalTheory_TorsionFormCompare_exists_represents
import Theorems.hex_70.hex_ea.Thm_GlobalTheory_TorsionFormCompare_formalEq_iff
import Theorems.hex_b2.hex_d5.Thm_GlobalTheory_TorsionFormCompare_isPull_iff_comp
import Theorems.hex_d4.hex_a2.Thm_GlobalTheory_TorsionFormCompare_tors_iff
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8e.hex_72.Thm_GlobalTheory_TorusModel_eq_of_hasCoords
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_TorusModel_hasCoords_pull
import Theorems.hex_91.hex_94.Thm_GlobalTheory_TorusModel_isPointOf_iff_thick
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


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
open GlobalTheory GlobalTheory.TorsMono
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
open GlobalTheory.TorusModel GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.TorsionFormCompare
namespace GlobalTheory.TorsMono
theorem _root_.solution : AllFlat fun {E} _ _ _ {H} {R} _ _ _ {t} P {W} ψW k => ∀ (N : Over (Sp R)) (g₀ : GtPt P.D.toPre N) (x₀ : N ⟶ t.G), IsFinite N.hom → GtTors k g₀ → (∀ (T : Over (Sp R)) (g : GtPt P.D.toPre T), GtTors k g → ∃! h : T ⟶ N, GtPt.IsPull h.left g₀ g) → FormalEq P.U.toUnifPre x₀ g₀ → Mono x₀ := by
  intro E _ _ _ H R _ _ _ _ hR t P W _ _ ψW k _ N g₀ x₀ hN hg hu hF
  have := hR.1
  obtain ⟨Gt, _, _, Φ, hΦ, -⟩ := exists_represents P.D.toPre
  obtain ⟨c₀, rfl⟩ := (Φ N).surjective g₀
  have hc₀ := (tors_iff hΦ k c₀).1 hg
  have hp := (formalEq_iff _ _ _).1 hF
  have univ : ∀ {T} (x : T ⟶ Gt), x ^ k = 1 → ∃! h : T ⟶ N, h ≫ c₀ = x := fun {T} x hx =>
    (existsUnique_congr fun h => isPull_iff_comp hΦ h c₀ x).1 (hu T _ ((tors_iff hΦ k x).2 hx))
  have tz : ∀ {T} (h : T ⟶ N), (h ≫ c₀) ^ k = 1 := fun h => by rw [← MonObj.comp_pow, hc₀, MonObj.comp_one]
  have canc : ∀ {T} {h h' : T ⟶ N}, h ≫ c₀ = h' ≫ c₀ → h = h' := fun {T h h'} e => (univ _ (tz h')).unique e rfl
  have pt : ∀ {T} (h : T ⟶ N), IsPointOf P.U.toUnifPre (Φ T (h ≫ c₀)) (h ≫ x₀) := fun h => hp.pull h (hΦ.1 _ _ h c₀)
  have : IsAffine N.left := isAffine_of_isAffineHom N.hom
  have : IsSeparated t.G.hom := t.semi.separated
  have : IsFinite x₀.left := by
    have : IsFinite (x₀.left ≫ t.G.hom) := by rw [Over.w]; exact hN
    exact IsFinite.of_comp _ t.G.hom
  let Q : Over (Sp R) := Over.mk (pullback.fst x₀.left x₀.left ≫ N.hom)
  have : IsFinite Q.hom := inferInstanceAs (IsFinite (pullback.fst x₀.left x₀.left ≫ N.hom))
  let p₁ : Q ⟶ N := Over.homMk (pullback.fst x₀.left x₀.left) rfl
  let p₂ : Q ⟶ N := Over.homMk (pullback.snd x₀.left x₀.left) (by
    show _ = pullback.fst x₀.left x₀.left ≫ N.hom
    rw [← Over.w x₀, pullback.condition_assoc])
  have hx : p₁ ≫ x₀ = p₂ ≫ x₀ := Over.OverMorphism.ext pullback.condition
  have key : p₁.left = p₂.left := hom_ext_of_isFinite Q fun e => by
    have pl : ∀ w : Q ⟶ N, HasCoords P.U.toUnifPre e (Φ _ (fstG (maximalIdeal R) e Q ≫ w ≫ c₀)) (𝟙 _)
        (thickHom (maximalIdeal R) e (w ≫ x₀)) := fun w => by
      rw [← hasCoords_pull (hΦ.1 _ _ (fstG (maximalIdeal R) e Q) (w ≫ c₀)), Category.id_comp]
      exact (isPointOf_iff_thick _ _ _).1 (pt w) e
    have e₁ := (Φ _).injective (eq_of_hasCoords (pl p₁) (hx ▸ pl p₂))
    rw [← Category.assoc, ← Category.assoc] at e₁
    exact congrArg (·.left) (canc e₁)
  have key' : pullback.fst x₀.left x₀.left = pullback.snd x₀.left x₀.left := key
  refine ⟨fun h h' e => Over.OverMorphism.ext ?_⟩
  have e' : h.left ≫ x₀.left = h'.left ≫ x₀.left := congrArg (·.left) e
  rw [← pullback.lift_fst _ _ e', key', pullback.lift_snd]
end GlobalTheory.TorsMono
