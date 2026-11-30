-- Prove2me | solution 1 for GlobalTheory.ThetaLocal.exists_local_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:09:35.258125+00:00
-- url     : https://prove2.me/submissions/e97ae0a3-0fbf-495f-abd0-332487de36e0

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_4f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RegularOfBoundedAtPadicAlgClPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAddExtension
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLineBundleOfNormOneGenerators
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalSectionNeZeroOnFibres
import Theorems.hex_74.hex_94.Thm_GlobalTheory_ThetaLocal_isUnit_gs_iff_mem
import Theorems.hex_95.hex_90.Thm_GlobalTheory_ThetaLocal_fn_eq_of_generic
import Theorems.hex_8f.hex_10.Thm_GlobalTheory_ThetaLocal_exists_ratio
import Theorems.hex_86.hex_7a.Thm_GlobalTheory_NormGlue_exists_generic
import Theorems.hex_14.hex_8c.Thm_GlobalTheory_regular_of_bounded_at_padicAlgCl_points
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
open GlobalTheory
open GlobalTheory.ThetaLocal
open NormGlue
namespace GlobalTheory.ThetaLocal
theorem _root_.solution {G Z X : Scheme.{0}} (p₁ p₂ : X ⟶ G) [IsIntegral X] (π : X ⟶ Sp ℤ)
    [Flat π] [LocallyOfFiniteType π] (hX : Geo.Tor.IsNormalScheme X) (h : G ⟶ Z) (hp : IsPullback p₁ p₂ h h)
    (M : LB G) (E : M.ι → G.Opens) (hE : ∀ i, E i ≤ M.U i)
    (hne : ∀ i, (M.U i : Set G).Nonempty → (E i : Set G).Nonempty) (t : ∀ i, Γ(G, E i)ˣ)
    (ht : ∀ i k (Y : Scheme.{0}) (r : Y ⟶ G) (y : Y), r y ∈ E i → r y ∈ E k →
      gm r y _ (t i) = gm r y _ (M.g i k) * gm r y _ (t k))
    (Om : Set G) (hδ : ∀ (p : ℕ) [Fact p.Prime] (y : Sp (PadicAlgCl p) ⟶ Z), ∃ δ : ℝ, 0 < δ ∧
      ∀ (b : Sp (OO p) ⟶ G) (i : M.ι), (gPt p ≫ b) ≫ h = y → b (cPt p) ∈ M.U i → Set.range (gPt p ≫ b) ⊆ E i →
        ‖valF (gPt p ≫ b) _ (t i).val‖ ≤ δ ∧ (b (cPt p) ∈ Om → ‖valF (gPt p ≫ b) _ (t i).val‖ = δ))
    (W : G.Opens) (i₀ : M.ι) (hW : W ≤ M.U i₀) (hWO : (W : Set G) ⊆ Om) (hWne : (W : Set G).Nonempty)
    (N : Z.Opens) (b : N.toScheme ⟶ G) (hb : b ≫ h = N.ι) (hbW : ∀ z, b z ∈ W) :
    ∃ σ : LB.Sec (M.pull (h ⁻¹ᵁ N).ι), ∀ z' ∈ N, ∃ x ∈ Out.nonzeroLocus σ, h ((h ⁻¹ᵁ N).ι x) = z' := by
  obtain ⟨ξ, hξ⟩ := exists_generic X
  let Δ : G ⟶ X := hp.lift (𝟙 G) (𝟙 G) rfl
  have g₁ : ∀ O : G.Opens, (O : Set G).Nonempty → p₁ ξ ∈ O := fun O ⟨y, hy⟩ =>
    hξ (p₁ ⁻¹ᵁ O) ⟨Δ y, by
      change (Δ ≫ p₁) y ∈ O
      rw [hp.lift_fst]; exact hy⟩
  have g₂ : ∀ O : G.Opens, (O : Set G).Nonempty → p₂ ξ ∈ O := fun O ⟨y, hy⟩ =>
    hξ (p₂ ⁻¹ᵁ O) ⟨Δ y, by
      change (Δ ≫ p₂) y ∈ O
      rw [hp.lift_snd]; exact hy⟩
  have hW₁ := g₁ W hWne
  have hW₂ := g₂ W hWne
  have hE₂ := g₂ (E i₀) (hne _ ⟨_, hW hW₂⟩)
  have hE₁ : ∀ k, p₁ ξ ∈ M.U k → p₁ ξ ∈ E k := fun k hk => g₁ _ (hne _ ⟨_, hk⟩)
  have ll := GlobalTheory.regular_of_bounded_at_padicAlgCl_points.2 X π hX
  have nrm : ∀ k (V : X.Opens) (h₁ : V ≤ p₁ ⁻¹ᵁ E k) (h₂ : V ≤ p₂ ⁻¹ᵁ E i₀), ∃ u : Γ(X, V)ˣ,
      (ξ ∈ V → gm (𝟙 X) ξ V u = gm p₁ ξ _ (t k) * (gm p₂ ξ _ (t i₀))⁻¹) ∧
      ∀ (p : ℕ) [Fact p.Prime] (c : Sp (OO p) ⟶ X), p₁ (c (cPt p)) ∈ M.U k → p₂ (c (cPt p)) ∈ W →
        Set.range (gPt p ≫ c) ⊆ V → ‖valF (gPt p ≫ c) V u.val‖ ≤ 1 ∧
          (p₁ (c (cPt p)) ∈ W → ‖valF (gPt p ≫ c) V u.val‖ = 1) := by
    intro k V h₁ h₂
    obtain ⟨u, hu, hu'⟩ := exists_ratio p₁ p₂ (t k) (t i₀) V h₁ h₂
    refine ⟨u, fun hm => by simpa only [Category.id_comp] using hu _ (𝟙 X) ξ hm, fun p _ c c₁ c₂ hc => ?_⟩
    obtain ⟨δ, hδ₀, H⟩ := hδ p ((gPt p ≫ c ≫ p₁) ≫ h)
    have e := hu' p _ hc
    have a₁ := H (c ≫ p₁) k rfl c₁ (by rintro _ ⟨s, rfl⟩; exact h₁ (hc ⟨s, rfl⟩))
    have a₂ := (H (c ≫ p₂) i₀ (by simp only [Category.assoc, hp.w]) (hW c₂)
      (by rintro _ ⟨s, rfl⟩; exact h₂ (hc ⟨s, rfl⟩))).2 (hWO c₂)
    rw [Category.assoc, Category.assoc, a₂] at e
    refine ⟨?_, fun c₃ => ?_⟩
    · have := a₁.1
      rw [← e] at this
      exact le_of_mul_le_mul_right (by simpa using this) hδ₀
    · have := a₁.2 (hWO c₃)
      rw [← e] at this
      exact mul_right_cancel₀ hδ₀.ne' (by simpa using this)
  have key : ∀ k, ∃ f : Γ(X, p₁ ⁻¹ᵁ M.U k ⊓ p₂ ⁻¹ᵁ W), p₁ ξ ∈ M.U k →
      gs (𝟙 X) ξ _ f = (gm p₁ ξ _ (t k) * (gm p₂ ξ _ (t i₀))⁻¹).val := by
    intro k
    by_cases hk : p₁ ξ ∈ M.U k
    · have hm : ξ ∈ p₁ ⁻¹ᵁ E k ⊓ p₂ ⁻¹ᵁ E i₀ ⊓ p₂ ⁻¹ᵁ W := ⟨⟨hE₁ k hk, hE₂⟩, hW₂⟩
      obtain ⟨u, hu, hu'⟩ := nrm k (p₁ ⁻¹ᵁ E k ⊓ p₂ ⁻¹ᵁ E i₀ ⊓ p₂ ⁻¹ᵁ W) (inf_le_left.trans inf_le_left)
        (inf_le_left.trans inf_le_right)
      have le : p₁ ⁻¹ᵁ E k ⊓ p₂ ⁻¹ᵁ E i₀ ⊓ p₂ ⁻¹ᵁ W ≤ p₁ ⁻¹ᵁ M.U k ⊓ p₂ ⁻¹ᵁ W :=
        fun x hx => ⟨hE k hx.1.1, hx.2⟩
      obtain ⟨f, hf, -⟩ := (ll _ _ le u.val ⟨ξ, hm⟩).1 fun p _ c hc hr => (hu' p c hc.1 hc.2 hr).1
      refine ⟨f, fun _ => ?_⟩
      rw [← hu hm, ← gs_unit _ ξ _ hm, ← hf, gs_res _ ξ le hm]
    · exact ⟨0, fun hk' => (hk hk').elim⟩
  choose f hf using key
  have compat : ∀ k k' (Y : Scheme.{0}) (r : Y ⟶ X) (y : Y), p₁ (r y) ∈ M.U k → p₁ (r y) ∈ M.U k' → p₂ (r y) ∈ W →
      gs r y _ (f k) = (gm (r ≫ p₁) y _ (M.g k k')).val * gs r y _ (f k') := by
    intro k k'
    let O : X.Opens := p₁ ⁻¹ᵁ (M.U k ⊓ M.U k') ⊓ p₂ ⁻¹ᵁ W
    have l₁ : O ≤ p₁ ⁻¹ᵁ M.U k ⊓ p₂ ⁻¹ᵁ W := fun x hx => ⟨hx.1.1, hx.2⟩
    have l₂ : O ≤ p₁ ⁻¹ᵁ M.U k' ⊓ p₂ ⁻¹ᵁ W := fun x hx => ⟨hx.1.2, hx.2⟩
    have l₃ : O ≤ p₁ ⁻¹ᵁ (M.U k ⊓ M.U k') := inf_le_left
    have ev : ∀ (Y : Scheme.{0}) (r : Y ⟶ X) (y : Y), r y ∈ O →
        gs r y O (resG X l₁ (f k)) = gs r y _ (f k) ∧
        gs r y O ((Semi.res l₃ (pullU p₁ _ (M.g k k'))).val * resG X l₂ (f k')) =
          (gm (r ≫ p₁) y _ (M.g k k')).val * gs r y _ (f k') := fun Y r y hy =>
      ⟨gs_res r y l₁ hy _, by
        rw [gs_mul r y _ hy, gs_unit r y _ hy, gm_res r y l₃ hy, gm_pull r p₁ y _ (l₃ hy), gs_res r y l₂ hy]⟩
    have e : resG X l₁ (f k) = (Semi.res l₃ (pullU p₁ _ (M.g k k'))).val * resG X l₂ (f k') := by
      refine fn_eq_of_generic ξ hξ fun hm => ?_
      obtain ⟨e₁, e₂⟩ := ev _ (𝟙 X) ξ hm
      rw [e₁, e₂, hf k hm.1.1, hf k' hm.1.2, Category.id_comp, ht k k' _ p₁ ξ (hE₁ k hm.1.1) (hE₁ k' hm.1.2),
        ← Units.val_mul, _root_.mul_assoc]
    intro Y r y a₁ a₂ a₃
    obtain ⟨e₁, e₂⟩ := ev _ r y ⟨⟨a₁, a₂⟩, a₃⟩
    rw [← e₁, ← e₂, e]
  have unit : ∀ (Y : Scheme.{0}) (r : Y ⟶ X) (y : Y), p₁ (r y) ∈ W → p₂ (r y) ∈ W → IsUnit (gs r y _ (f i₀)) := by
    have hm : ξ ∈ p₁ ⁻¹ᵁ E i₀ ⊓ p₂ ⁻¹ᵁ E i₀ ⊓ (p₁ ⁻¹ᵁ W ⊓ p₂ ⁻¹ᵁ W) := ⟨⟨hE₁ _ (hW hW₁), hE₂⟩, hW₁, hW₂⟩
    obtain ⟨u, hu, hu'⟩ := nrm i₀ (p₁ ⁻¹ᵁ E i₀ ⊓ p₂ ⁻¹ᵁ E i₀ ⊓ (p₁ ⁻¹ᵁ W ⊓ p₂ ⁻¹ᵁ W)) (inf_le_left.trans inf_le_left)
      (inf_le_left.trans inf_le_right)
    obtain ⟨ψ, hψ, e⟩ := (ll _ _ inf_le_right u.val ⟨ξ, hm⟩).2 u.isUnit fun p _ c hc hr =>
      (hu' p c (hW hc.1) hc.2 hr).2 hc.1
    have le : p₁ ⁻¹ᵁ W ⊓ p₂ ⁻¹ᵁ W ≤ p₁ ⁻¹ᵁ M.U i₀ ⊓ p₂ ⁻¹ᵁ W := fun x hx => ⟨hW hx.1, hx.2⟩
    have e' : resG X le (f i₀) = ψ := by
      refine fn_eq_of_generic ξ hξ fun hm' => ?_
      rw [gs_res _ ξ le hm', hf i₀ (hW hW₁), ← hu hm, ← gs_unit _ ξ _ hm, ← e, gs_res _ ξ inf_le_right hm]
    intro Y r y a₁ a₂
    have hy : r y ∈ p₁ ⁻¹ᵁ W ⊓ p₂ ⁻¹ᵁ W := ⟨a₁, a₂⟩
    rw [← gs_res r y le hy, e', gs_eq r y _ hy]
    exact (hψ.map _).map _
  let q : (h ⁻¹ᵁ N).toScheme ⟶ X := hp.lift (h ⁻¹ᵁ N).ι (h ∣_ N ≫ b) (by rw [Category.assoc, hb, morphismRestrict_ι])
  have q₁ : q ≫ p₁ = (h ⁻¹ᵁ N).ι := hp.lift_fst _ _ _
  have q₂ : q ≫ p₂ = h ∣_ N ≫ b := hp.lift_snd _ _ _
  have r₁ : ∀ x, p₁ (q x) = (h ⁻¹ᵁ N).ι x := fun x => by rw [← q₁]; rfl
  have r₂ : ∀ x, p₂ (q x) = b ((h ∣_ N) x) := fun x => congrArg (fun s : (h ⁻¹ᵁ N).toScheme ⟶ G => s x) q₂
  have le : ∀ J, (M.pull (h ⁻¹ᵁ N).ι).U J ≤ q ⁻¹ᵁ (p₁ ⁻¹ᵁ M.U (J PUnit.unit) ⊓ p₂ ⁻¹ᵁ W) := fun J x hx =>
    ⟨show p₁ (q x) ∈ M.U _ from (r₁ x).symm ▸ mem_pull.1 hx, show p₂ (q x) ∈ W from (r₂ x).symm ▸ hbW _⟩
  have ev : ∀ J x, x ∈ (M.pull (h ⁻¹ᵁ N).ι).U J →
      gs (𝟙 _) x _ (resG _ (le J) ((q.app _).hom (f (J PUnit.unit)))) = gs q x _ (f (J PUnit.unit)) := fun J x hx => by
    rw [gs_res _ x (le J) hx, gs_pull _ q x _ (le J hx), Category.id_comp]
  refine ⟨⟨fun J => resG _ (le J) ((q.app _).hom (f (J PUnit.unit))), fun J J' => fn_ext fun x hx => ?_⟩,
    fun z' hz' => ?_⟩
  · rw [gs_res _ x inf_le_left hx, gs_mul _ x _ hx, gs_res _ x inf_le_right hx, ev J x hx.1, ev J' x hx.2,
      gs_unit _ x _ hx, gm_pull_g M _ _ x J J' hx.1 hx.2, Category.id_comp,
      compat _ _ _ q x (le J hx.1).1 (le J' hx.2).1 (le J hx.1).2, q₁]
  · have e₀ : h (b ⟨z', hz'⟩) = z' := congrArg (fun s : N.toScheme ⟶ Z => s ⟨z', hz'⟩) hb
    let x : (h ⁻¹ᵁ N).toScheme := ⟨b ⟨z', hz'⟩, show h (b ⟨z', hz'⟩) ∈ N from e₀.symm ▸ hz'⟩
    have hx : x ∈ (M.pull (h ⁻¹ᵁ N).ι).U (fun _ => i₀) := mem_pull.2 (hW (hbW _))
    refine ⟨x, TopologicalSpace.Opens.mem_iSup.2 ⟨fun _ => i₀, ?_⟩, e₀⟩
    refine (isUnit_gs_iff_mem (𝟙 _) x _ hx _).1 ?_
    rw [ev _ x hx]
    exact unit _ q x ((r₁ x).symm ▸ hbW _) ((r₂ x).symm ▸ hbW _)
end GlobalTheory.ThetaLocal
