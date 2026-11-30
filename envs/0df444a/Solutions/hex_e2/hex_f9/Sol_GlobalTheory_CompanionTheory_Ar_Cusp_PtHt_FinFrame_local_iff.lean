-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame.local_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:14:52.263885+00:00
-- url     : https://prove2.me/submissions/88c93db4-8371-48c6-b1a4-8af10f520d5d

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_da.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValues
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_9f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompat
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Theorems.hex_8f.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_span_sat_iff
import Theorems.hex_ce.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_reg_value
import Theorems.hex_cb.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PtHt_FinFrame_val_sum
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_58.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_c8.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_ValAt_unique
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PtHt GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li]
variable {L : Type} [Field L] [NumberField L] {V : Type} [AddCommGroup V] [Module L V] [Module (𝓞 L) V]
  [IsScalarTower (𝓞 L) L V]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
theorem _root_.solution (hξ : IsCptGen ξ) (all : ∀ q : X, genPt ξ ⤳ q) (z : Sp (𝓞 L) ⟶ X) (M : LieModel G ξ Li)
    (ML : LieModel G (spMap (algebraMap (𝓞 L) L) ≫ z) V) (Vl : Lat ξ Li) (𝔭 : PrimeSpectrum (𝓞 L)) {m : ℕ}
    {b : Fin m → Li} {g : Fin m → V} (hb : Vl.IsFrameAt b ⟨z 𝔭, all _⟩)
    (hg : ∀ k, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) (b k) (ML.pt (g k))) (x : V) :
    x ∈ Submodule.span (𝓞 L) {x | ∃ s ∉ 𝔭.asIdeal, s • x ∈ Submodule.span (𝓞 L)
      {x' | ∃ e ∈ Vl ⟨z 𝔭, all _⟩, M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) e (ML.pt x')}} ↔
    ∃ t ∉ 𝔭.asIdeal, t • x ∈ Submodule.span (𝓞 L) (Set.range g) := by
  refine span_sat_iff 𝔭.asIdeal (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_) x
  · rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨b k, ?_, hg k⟩
    rw [hb.2]
    exact Submodule.subset_span ⟨k, rfl⟩
  · rintro x' ⟨e, he, hv⟩
    rw [hb.2] at he
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 he
    have hr := fun i => reg_value z hξ 𝔭 (all _) (c i).2
    choose r t n hr ht hn using hr
    have hv' : M.ValAt (spMap (algebraMap (𝓞 L) L) ≫ z) (∑ i, (c i : Ω) • b i) (ML.pt (∑ i, r i • g i)) :=
      val_sum (all _) hr hg
    have hx : x' = ∑ i, r i • g i := ML.inj (LieModel.ValAt.unique hξ hv hv')
    rw [hx]
    refine sum_mem fun i _ => ?_
    refine ⟨t i, ht i, ?_⟩
    have e1 : t i • r i • g i = n i • g i := by
      rw [← algebraMap_smul L (t i), smul_smul, hn i, algebraMap_smul]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.FinFrame
