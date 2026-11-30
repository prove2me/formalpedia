-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_segreJoin_le_9af570fabf4e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:58:35.146844+00:00
-- url     : https://prove2.me/submissions/cb3acd85-8067-4fcb-b5b5-33d125b2c8ba

import Mathlib
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_14.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSegreBase
import Theorems.hex_4f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_3220b8bf4809
import Theorems.hex_04.hex_52.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreChart_eta_fad50a9f266b
import Theorems.hex_e8.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreVec_ne_zero_238326348728
import Theorems.hex_df.hex_11.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreBlock_le_cd8ae8a23300

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (joinVec joinChart oneBlock pullDeg locIn modelPts)
open GroundTheory.Heights₂.Heights.NumbersDVR (segreVec)
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type}
  {Ω : Type} [Field Ω] [Algebra S Ω] (y : (Σ k, ι k) → Ω)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution [DecidableEq K] :
    modelPts S (segreJoin y) ⊆ modelPts S (oneBlock (segreVec y)) := by
  rintro _ ⟨C, hC, P, hP, rfl⟩
  obtain ⟨d, c, rfl⟩ := segreChart_eta C
  have hd : segreVec y d ≠ 0 := hC (Sum.inl ())
  have hc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => hC (Sum.inr k)
  have h := segreBlock_le (S := S) y d c
  refine ⟨fun _ => d, fun _ => hd, P.comap (Subalgebra.inclusion h), inferInstance, ?_⟩
  refine locIn_eq_of_le _ _ h P ?_
  intro r
  obtain ⟨n, hn⟩ := exists_mul_pow_mem y d c hc r.2
  have hu : segreVec y c / segreVec y d ∈
      chartRingOver S (oneBlock (segreVec y)) (fun _ : Unit => d) :=
    Algebra.subset_adjoin ⟨⟨(), c⟩, rfl⟩
  have hv : segreVec y d / segreVec y c ∈ chartRingOver S (segreJoin y) (segreChart d c) := by
    unfold segreVec
    rw [← Finset.prod_div_distrib]
    exact Subalgebra.prod_mem _ fun k _ => Algebra.subset_adjoin ⟨⟨Sum.inr k, d k⟩, rfl⟩
  have hvu : segreVec y d / segreVec y c * (segreVec y c / segreVec y d) = 1 := by
    field_simp [hd, segreVec_ne_zero y hc]
  refine ⟨⟨_, pow_mem hu n⟩, ?_, hn⟩
  intro hm
  have h1 := P.mul_mem_left (⟨_, pow_mem hv n⟩ : chartRingOver S (segreJoin y) (segreChart d c)) hm
  have e : (⟨_, pow_mem hv n⟩ : chartRingOver S (segreJoin y) (segreChart d c)) *
      Subalgebra.inclusion h ⟨_, pow_mem hu n⟩ = 1 := by
    apply Subtype.ext
    show (segreVec y d / segreVec y c) ^ n * (segreVec y c / segreVec y d) ^ n = 1
    rw [← mul_pow, hvu, one_pow]
  rw [e] at h1
  exact (Ideal.ne_top_iff_one P).mp hP.ne_top h1
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
