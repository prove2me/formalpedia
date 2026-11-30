-- Prove2me | solution 1 for PositivityTheory.Xgn.adapted_eigenbasis_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:31:39.791416+00:00
-- url     : https://prove2.me/submissions/8fd54b31-5097-4bde-ab3b-564cfd7dab85

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_8a.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_AdaptedEigenbasisExists
import Theorems.hex_35.hex_cf.Thm_PositivityTheory_Xgn_AdaptedEigenbasis_exists_dual
import Theorems.hex_3f.hex_dd.Thm_PositivityTheory_Xgn_AdaptedEigenbasis_form_eigProj
import Theorems.hex_90.hex_e0.Thm_PositivityTheory_Xgn_AdaptedEigenbasis_eigProj_fst
import Theorems.hex_d6.hex_f5.Thm_PositivityTheory_Xgn_AdaptedEigenbasis_inr_mem_iff
import Theorems.hex_c5.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_eigProj_act
import Theorems.hex_b0.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_mem
import Theorems.hex_fe.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_eigProj_of_mem
import Theorems.hex_29.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_HT_LatBasic_mem_eigSp
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory.Xgn.AdaptedEigenbasis
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (K W : Type) [Field K] [CharZero K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] (ρ : 𝓞 E →+* Module.End K W) (ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)) (bar : 𝓞 E ≃+* 𝓞 E) (σ σ' : E →+* K) (p q : ℕ) (v : Fin p → W) (w : Fin q → W), (∀ a y, (ρH a y).1 = ρ a y.1) → (∀ a φ, ρH a (0, φ) = (0, φ ∘ₗ ρ (bar a))) → (∀ a : 𝓞 E, σ' (a : E) = σ (bar a : 𝓞 E)) → (∀ a, bar (bar a) = a) → LinearIndependent K v → Submodule.span K (Set.range v) = HT.eigSp ρ σ → LinearIndependent K w → Submodule.span K (Set.range w) = HT.eigSp ρ σ' → ∃ u, IsAdapted ρH σ v w u ∧ LinearIndependent K u ∧ Submodule.span K (Set.range u) = HT.eigSp ρH σ := by
  intro E _ _ K W _ _ _ _ _ ρ ρH bar σ σ' p q v w h1 h2 hσ hb hv hvs hw hws
  obtain ⟨f, hf⟩ := exists_dual hw
  have hvm : ∀ i, v i ∈ HT.eigSp ρ σ := fun i => hvs ▸ Submodule.subset_span ⟨i, rfl⟩
  have hwm : ∀ j, w j ∈ HT.eigSp ρ σ' := fun j => hws ▸ Submodule.subset_span ⟨j, rfl⟩
  set φ : Fin q → Module.Dual K W := fun j => f j ∘ₗ HT.eigProj ρ σ' with hφ
  have hφw : ∀ j j', φ j (w j') = if j = j' then 1 else 0 := fun j j' => by
    simp only [hφ, LinearMap.comp_apply, HT.LatBasic.eigProj_of_mem (hwm j'), hf]
  have hφe : ∀ j (b : 𝓞 E) x, φ j (ρ b x) = σ' (b : E) * φ j x := fun j b x => by
    simp only [hφ, LinearMap.comp_apply, HodgeDeterminantLattice.eigProj_act, map_smul, smul_eq_mul]
  set l : Fin p → W × Module.Dual K W := fun i => HT.eigProj ρH σ (v i, 0) with hl
  have hl1 : ∀ i, (l i).1 = v i := fun i => by
    simp only [hl, eigProj_fst h1, HT.LatBasic.eigProj_of_mem (hvm i)]
  have hlm : ∀ i, l i ∈ HT.eigSp ρH σ := fun i => HT.LatBasic.eigProj_mem _ _ _
  have hum : ∀ i, Fin.addCases (motive := fun _ => W × Module.Dual K W) l (fun j => (0, φ j)) i ∈
      HT.eigSp ρH σ := fun i => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simpa only [Fin.addCases_left] using hlm i
    · simpa only [Fin.addCases_right] using (inr_mem_iff h2 hσ hb _).2 (hφe j)
  refine ⟨Fin.addCases (motive := fun _ => W × Module.Dual K W) l (fun j => (0, φ j)),
    ⟨hum, fun i => by simp only [Fin.addCases_left, hl1],
      fun j => by simp only [Fin.addCases_right, hφw, implies_true, and_self]⟩, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_add] at hc
    simp only [Fin.addCases_left, Fin.addCases_right] at hc
    have hc1 : ∀ i, c (Fin.castAdd q i) = 0 := by
      refine Fintype.linearIndependent_iff.1 hv _ ?_
      have := congrArg Prod.fst hc
      simpa [Prod.fst_sum, hl1] using this
    intro i
    refine Fin.addCases hc1 (fun j => ?_) i
    have := LinearMap.congr_fun (congrArg Prod.snd hc) (w j)
    simpa [Prod.snd_sum, hc1, hφw] using this
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hum i
    · intro y hy
      have hy1 : y.1 ∈ Submodule.span K (Set.range v) := by
        rw [hvs, HT.LatBasic.mem_eigSp]
        intro a
        rw [← h1, HT.LatBasic.mem_eigSp.1 hy a, Prod.smul_fst]
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hy1
      set z := y - ∑ i, c i • l i with hz
      have hzm : z ∈ HT.eigSp ρH σ :=
        sub_mem hy (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hlm i))
      have hz1 : z = (0, z.2) := Prod.ext (by simp [hz, Prod.fst_sum, hl1, hc]) rfl
      rw [hz1, inr_mem_iff h2 hσ hb] at hzm
      have hz2 : z.2 = ∑ j, z.2 (w j) • φ j := by
        refine LinearMap.ext fun x => ?_
        have hx : HT.eigProj ρ σ' x ∈ Submodule.span K (Set.range w) := hws ▸ HT.LatBasic.eigProj_mem _ _ _
        obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
        have hd' : ∀ j, φ j x = d j := fun j => by
          rw [← form_eigProj (hφe j) x, ← hd]
          simp [hφw]
        rw [← form_eigProj hzm x, ← hd]
        simp [hd', mul_comm]
      have e : y = ∑ i, c i • l i + ∑ j, z.2 (w j) • ((0, φ j) : W × Module.Dual K W) := by
        rw [← sub_eq_iff_eq_add', ← hz]
        refine Prod.ext ?_ ?_
        · rw [hz1]
          simp [Prod.fst_sum]
        · rw [Prod.snd_sum]
          exact hz2
      rw [e]
      refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨Fin.castAdd q i, by simp only [Fin.addCases_left]⟩)) (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.natAdd p j, by simp only [Fin.addCases_right]⟩))
end PositivityTheory.Xgn
