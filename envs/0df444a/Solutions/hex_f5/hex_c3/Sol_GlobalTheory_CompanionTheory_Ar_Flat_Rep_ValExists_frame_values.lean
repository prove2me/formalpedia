-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists.frame_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:41:42.512129+00:00
-- url     : https://prove2.me/submissions/5a2aa4bb-3110-440a-a1ab-fb6388f9d486

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_b7.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_VectorsAtComplexPoint
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelEigenvectorsActionStatement
import Definitions.hex_d0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrame
import Theorems.hex_7f.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_ev_mem_span
import Theorems.hex_f7.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_ValExists_span_ev_le
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_tanEquiv_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanEquiv_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory.CompanionTheory.Ar.Flat.Rep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
variable {Ω F V ER : Type} [Field Ω] [Field F] [AddCommGroup V] [Module Ω V] [AddCommGroup ER] [Module F ER]
  {A : Subring Ω} {L : Submodule A V}
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
theorem _root_.solution {O I : Type} (ev : L →+ ER) (hev : ∀ a : A, ∃ r : F, ∀ e : L, ev (a • e) = r • ev e)
    (hspan : Submodule.span F (Set.range ev) = ⊤) {g : ℕ} (hER : Module.finrank F ER = g)
    (c : Fin g → L) (hcli : LinearIndependent Ω fun i => (c i : V))
    (hcL : ∀ e : L, e ∈ Submodule.span A (Set.range c))
    (S : I → Finset (Fin g)) (hcov : ∀ i, ∃ s, i ∈ S s)
    (T : O → (ER →ₗ[F] ER)) (χ : I → O → F)
    (hT : ∀ s, ∀ i ∈ S s, ∀ a, T a (ev (c i)) = χ s a • ev (c i))
    (hχ : ∀ s t, s ≠ t → ∃ a, χ s a ≠ χ t a) (s₀ : I) {n : ℕ} (b : Fin n → L)
    (hbli : LinearIndependent Ω fun i => (b i : V))
    (hbs : Submodule.span A (Set.range fun i => (b i : V)) =
      Submodule.span A ((fun i => (c i : V)) '' (S s₀ : Set (Fin g)))) :
    LinearIndependent F (fun i => ev (b i)) ∧
      ∀ w, (∀ a, T a w = χ s₀ a • w) → w ∈ Submodule.span F (Set.range fun i => ev (b i)) := by
  classical
  let f : Fin g → ER := fun i => ev (c i)
  have hfspan : ⊤ ≤ Submodule.span F (Set.range f) := by
    rw [← hspan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, rfl⟩
    have := ev_mem_span ev hev _ e (hcL e)
    rwa [← Set.range_comp] at this
  have hcard : Fintype.card (Fin g) = Module.finrank F ER := by simp [hER]
  haveI : Module.Finite F ER := ⟨⟨Finset.univ.image f, by
    rw [eq_top_iff]; simpa using hfspan⟩⟩
  have hfli : LinearIndependent F f := linearIndependent_of_top_le_span_of_card_eq_finrank hfspan hcard

  have himg : (fun i => (c i : V)) '' (S s₀ : Set (Fin g)) = Subtype.val '' (c '' (S s₀ : Set (Fin g))) := by
    rw [Set.image_image]
  have hrng : (Set.range fun i => (b i : V)) = Subtype.val '' Set.range b := by
    rw [← Set.range_comp]; rfl
  have hF : Submodule.span F (Set.range fun i => ev (b i)) = Submodule.span F (f '' (S s₀ : Set (Fin g))) := by
    have e1 : (Set.range fun i => ev (b i)) = ev '' Set.range b := by
      rw [← Set.range_comp]; rfl
    have e2 : f '' (S s₀ : Set (Fin g)) = ev '' (c '' (S s₀ : Set (Fin g))) := by
      rw [Set.image_image]
    rw [e1, e2]
    refine le_antisymm (span_ev_le ev hev _ _ ?_) (span_ev_le ev hev _ _ ?_)
    · rw [← himg, ← hrng, hbs]
    · rw [← himg, ← hrng, hbs]

  have hΩ : Submodule.span Ω (Set.range fun i => (b i : V)) =
      Submodule.span Ω ((fun i => (c i : V)) '' (S s₀ : Set (Fin g))) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · intro v hv
      have h1 : v ∈ Submodule.span A ((fun i => (c i : V)) '' (S s₀ : Set (Fin g))) := by
        rw [← hbs]; exact Submodule.subset_span hv
      exact Submodule.span_le_restrictScalars A Ω _ h1
    · intro v hv
      have h1 : v ∈ Submodule.span A (Set.range fun i => (b i : V)) := by
        rw [hbs]; exact Submodule.subset_span hv
      exact Submodule.span_le_restrictScalars A Ω _ h1
  have hsub : ∀ {K W : Type} [Field K] [AddCommGroup W] [Module K W] (u : Fin g → W), LinearIndependent K u →
      Module.finrank K (Submodule.span K (u '' (S s₀ : Set (Fin g)))) = (S s₀).card := by
    intro K W _ _ _ u hu
    have h1 : LinearIndependent K (fun i : (S s₀ : Set (Fin g)) => u i) := hu.comp _ Subtype.val_injective
    have h2 := finrank_span_eq_card h1
    rw [← Set.image_eq_range] at h2
    simpa using h2
  have hcardn : n = (S s₀).card := by
    have h1 := finrank_span_eq_card hbli
    rw [hΩ, hsub _ hcli] at h1
    simpa using h1.symm
  refine ⟨?_, fun w hw => ?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span]
    show _ = Module.finrank F (Submodule.span F (Set.range fun i => ev (b i)))
    rw [hF, hsub f hfli]
    simp [hcardn]
  · rw [hF]
    let B : Module.Basis (Fin g) F ER := Module.Basis.mk hfli hfspan
    have hB : ∀ i, B i = f i := fun i => by simp [B]
    choose t ht using hcov
    let d : Fin g → F := fun i => B.repr w i
    have hw' : w = ∑ i, d i • f i := by
      conv_lhs => rw [← B.sum_repr w]
      exact Finset.sum_congr rfl fun i _ => by rw [hB]
    have hz : ∀ i, d i ≠ 0 → i ∈ S s₀ := by
      intro i hi
      by_contra hn
      have hne : t i ≠ s₀ := fun h => hn (h ▸ ht i)
      obtain ⟨a, ha⟩ := hχ _ _ hne
      have e1 : T a w = ∑ j, (d j * χ (t j) a) • B j := by
        conv_lhs => rw [hw', map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hB]
        show d j • T a (ev (c j)) = _
        rw [hT _ j (ht j), smul_smul]
      have e2 : T a w = ∑ j, (χ s₀ a * d j) • B j := by
        rw [hw a]
        conv_lhs => rw [hw', Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, hB]
      have e3 := congrArg (fun q => B.repr q i) (e1.symm.trans e2)
      simp only [Module.Basis.repr_sum_self] at e3
      have e4 : d i * (χ (t i) a - χ s₀ a) = 0 := by
        rw [mul_sub, e3, mul_comm]; ring
      exact (mul_eq_zero.1 e4).elim hi (fun h => ha (sub_eq_zero.1 h))
    rw [hw']
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : d i = 0
    · rw [hi, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hz i hi, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.Rep.ValExists
