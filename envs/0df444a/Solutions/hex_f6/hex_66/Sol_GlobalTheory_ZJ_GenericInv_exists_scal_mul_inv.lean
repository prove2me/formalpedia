-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericInv.exists_scal_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:40:12.079552+00:00
-- url     : https://prove2.me/submissions/140704f8-30ed-4fb0-9ce9-a521a08dde22

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_63.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsScalMulEqZero
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LinearMapEqZeroOfOneTmulMemRange
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_a4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericInvariantsGeneratedByRatios
import Theorems.hex_6a.hex_b5.Thm_GlobalTheory_ZJ_GenericInv_exists_universal
import Theorems.hex_23.hex_36.Thm_GlobalTheory_ZJ_GenericInv_range_jK
import Theorems.hex_ba.hex_b3.Thm_GlobalTheory_ZJ_GenericInv_pull_eq
import Theorems.hex_70.hex_38.Thm_GlobalTheory_GenericEq_appTop_scal
import Theorems.hex_4f.hex_8e.Thm_GlobalTheory_GenericEq_exists_scal_mul_eq_zero
import Theorems.hex_86.hex_ac.Thm_GlobalTheory_ZJ_SplitPull_appTop_appLE
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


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
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericInv
open SplitPull
open scoped TensorProduct
namespace GlobalTheory.ZJ.GenericInv
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {G : Over (Sp R)} [GrpObj G]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] (C : Charts G.left)
    [IsAffineHom (pullback.fst G.hom (Out.jK R))] {a} (h₁ : ⊤ ≤ eSec G ⁻¹ᵁ C.W a) (V : G.left.Opens)
    (x : Γ(G.left, V))
    (H : ∀ (Y : Over (Sp (FractionRing R))) (k g : Y ⟶ (Over.pullback (Out.jK R)).obj G),
      Charts.InK (H := (Over.pullback (Out.jK R)).obj G) (C.pull (pullback.fst G.hom (Out.jK R))) a k →
      ∀ h h', ((k * g).left.appLE (pullback.fst G.hom (Out.jK R) ⁻¹ᵁ V) ⊤ h').hom
          (((pullback.fst G.hom (Out.jK R)).app V).hom x) =
        (g.left.appLE (pullback.fst G.hom (Out.jK R) ⁻¹ᵁ V) ⊤ h).hom
          (((pullback.fst G.hom (Out.jK R)).app V).hom x)) :
    ∃ b : R, b ≠ 0 ∧ ∀ (Y : Over (Sp R)) (k g : Y ⟶ G), C.InK a k → ∀ h h',
      Out.scal Y.hom b * (((k * g).left.appLE V ⊤ h').hom x - (g.left.appLE V ⊤ h).hom x) = 0 := by
  obtain ⟨E, k₀, g₀, him, hk₀, hg₀, hm₀, hE⟩ := exists_universal C h₁ V
  have i₁ : LocallyOfFiniteType (G ⊗ G).hom := inferInstanceAs (LocallyOfFiniteType (pullback.fst G.hom G.hom ≫ G.hom))
  have i₂ : QuasiCompact (G ⊗ G).hom := inferInstanceAs (QuasiCompact (pullback.fst G.hom G.hom ≫ G.hom))
  have : IsLocallyNoetherian (G ⊗ G).left := LocallyOfFiniteType.isLocallyNoetherian (G ⊗ G).hom
  have : CompactSpace (G ⊗ G).left := QuasiCompact.compactSpace_of_compactSpace (G ⊗ G).hom
  have : IsNoetherian (G ⊗ G).left := {}
  have : TopologicalSpace.NoetherianSpace E.left := (lift k₀ g₀).left.isEmbedding.isInducing.noetherianSpace
  have : LocallyOfFiniteType E.hom := by rw [← Over.w (lift k₀ g₀)]; infer_instance
  have : QuasiCompact E.hom := ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hD : Dense ({(⊥ : PrimeSpectrum R)} : Set (Sp R)) := by
    change Dense ({(⊥ : PrimeSpectrum R)} : Set (PrimeSpectrum R))
    rw [dense_iff_closure_eq, PrimeSpectrum.closure_singleton]
    exact PrimeSpectrum.zeroLocus_bot
  obtain ⟨b, hb0, hb⟩ := GenericEq.exists_scal_mul_eq_zero R E _ hD
    (((k₀ * g₀).left.appLE V ⊤ hm₀).hom x - (g₀.left.appLE V ⊤ hg₀).hom x) (by
    rintro _ rfl
    refine ⟨FractionRing R, inferInstance, Out.jK R, range_jK R, ?_⟩
    rw [map_sub, sub_eq_zero]
    exact pull_eq (isGrpPullback_pullback G (Out.jK R)) C V x H hk₀ hg₀ hm₀)
  refine ⟨b, hb0, fun Y k g hk h h' => ?_⟩
  obtain ⟨q, rfl, rfl⟩ := hE Y k g hk h h'
  have h0 := congrArg q.left.appTop.hom hb
  rw [map_mul, map_zero, map_sub, GenericEq.appTop_scal, Over.w,
    appTop_appLE q.left _ (q ≫ g₀).left rfl V hg₀ h,
    appTop_appLE q.left _ ((q ≫ k₀) * (q ≫ g₀)).left (by rw [← MonObj.comp_mul]; rfl) V hm₀ h'] at h0
  exact h0
end GlobalTheory.ZJ.GenericInv
