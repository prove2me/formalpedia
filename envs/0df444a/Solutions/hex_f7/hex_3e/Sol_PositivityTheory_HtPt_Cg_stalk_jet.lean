-- Prove2me | solution 1 for PositivityTheory.HtPt.Cg.stalk_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:50:32.98619+00:00
-- url     : https://prove2.me/submissions/b2eff73e-af50-42e7-a792-cabc0d44a4c2

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_7a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPowEqFractionRingOfPderivEqZero
import Definitions.hex_64.hex_70.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsLocalRingOfAug
import Definitions.hex_3c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TjEqZeroIff
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_09.hex_f4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdJet
import Definitions.hex_fc.hex_75.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_JetOfMono
import Theorems.hex_eb.hex_32.Thm_PositivityTheory_HtPt_Cg_jet_of_mono
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_62.hex_2c.Thm_GlobalTheory_StalkJet_exists_factor
import Theorems.hex_44.hex_23.Thm_GlobalTheory_StalkJet_isLocalRing_of_aug
import Theorems.hex_8e.hex_42.Thm_GlobalTheory_StalkJet_jet_of_mono
import Theorems.hex_ea.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_Chart_ker_jetAug_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cg
open IsLocalRing
variable {k : Type} [Field k] {Z : Scheme.{0}} {π : Z ⟶ Sp k} {κ : Type}
namespace PositivityTheory.HtPt.Cg
theorem _root_.solution {e : Sp k ⟶ Z} (he : e ≫ π = 𝟙 _) {m : ℕ} {x : Sp (Jet k κ m) ⟶ Z} (hu : UnivJet π e x)
    (hx : x ≫ π = spMap (algebraMap k _))
    (hxa : spMap ((jetAug : Jet k κ m →ₐ[k] k) : Jet k κ m →+* k) ≫ x = e)
    (b : Z) (hb : e (closedPoint k) = b) [alg : Algebra k (Z.presheaf.stalk b)]
    (hs : Z.fromSpecStalk b ≫ π = spMap (algebraMap k (Z.presheaf.stalk b))) :
    ∃ τ : Z.presheaf.stalk b →ₐ[k] Jet k κ m,
      spMap (τ : Z.presheaf.stalk b →+* Jet k κ m) ≫ Z.fromSpecStalk b = x ∧ Function.Surjective τ ∧
        ∀ a, τ a = 0 ↔ a ∈ maximalIdeal (Z.presheaf.stalk b) ^ (m + 1) := by
  let aJ : Jet k κ m →ₐ[k] k := jetAug
  have hJ : RingHom.ker aJ ^ (m + 1) = ⊥ := Chart.ker_jetAug_pow (R := k) κ m
  have := GlobalTheory.StalkJet.isLocalRing_of_aug aJ hJ
  have hxb : x (closedPoint _) = b := by
    have : IsLocalHom (aJ : Jet k κ m →+* k) :=
      IsLocalHom.of_surjective _ (fun c => ⟨algebraMap _ _ c, aJ.commutes c⟩)
    rw [← hb, ← hxa, ← IsLocalRing.comap_closedPoint (aJ : Jet k κ m →+* k)]
    rfl
  let s : Sp (Z.presheaf.stalk b) ⟶ Z := Z.fromSpecStalk b
  have : Mono s := inferInstanceAs (Mono (Z.fromSpecStalk b))
  have hs' : s ≫ π = spMap (algebraMap k (Z.presheaf.stalk b)) := hs
  obtain ⟨ε, hε⟩ : ∃ ε : Z.presheaf.stalk b →ₐ[k] k, spMap (ε : Z.presheaf.stalk b →+* k) ≫ s = e := by
    obtain ⟨ε, -, hε⟩ := @GlobalTheory.StalkJet.exists_factor k _ (Over.mk π) b alg hs k _ _ _
      (Over.homMk e (he.trans (Spec.map_id _).symm)) hb
    exact ⟨ε, hε⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Z.presheaf.stalk b →ₐ[k] Jet k κ m,
      spMap (τ : Z.presheaf.stalk b →+* Jet k κ m) ≫ s = x := by
    obtain ⟨τ, -, hτ⟩ := @GlobalTheory.StalkJet.exists_factor k _ (Over.mk π) b alg hs
      (Jet k κ m) _ _ _ (Over.homMk x hx) hxb
    exact ⟨τ, hτ⟩
  have hker : RingHom.ker ε = maximalIdeal _ :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ε (fun c => ⟨algebraMap _ _ c, ε.commutes c⟩))
  have := jet_of_mono hu hxa s hs' ε hε τ hτ
  rw [hker] at this
  exact ⟨τ, hτ, this⟩
end PositivityTheory.HtPt.Cg
