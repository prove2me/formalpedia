-- Prove2me | solution 1 for GlobalTheory.HeckeSplitGen.exists_mem_grpHF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:22:00.643167+00:00
-- url     : https://prove2.me/submissions/1560e403-1939-45d3-94c1-9cc57ca73332

import Mathlib
import Definitions.hex_32.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitLocF
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_ce.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSplitCongruenceIdelesOfFinPartEqOne
import Theorems.hex_43.hex_b7.Thm_GlobalTheory_HeckeSplitGen_incAF_eq_mkE
import Theorems.hex_72.hex_c2.Thm_GlobalTheory_HeckeSplitGen_cut_mkE
import Theorems.hex_a8.hex_58.Thm_GlobalTheory_HeckeSplitGen_mem_grpHF_of_good
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ab.hex_ae.Thm_GlobalTheory_HeckeSplitAll_Approx_norm_nat_le_one
import Theorems.hex_f6.hex_48.Thm_GlobalTheory_HeckeSplitAll_cut_inv
import Theorems.hex_92.hex_e4.Thm_GlobalTheory_HeckeSplitAll_cut_mul
import Theorems.hex_38.hex_57.Thm_GlobalTheory_HeckeSplitAll_cut_val
import Theorems.hex_c9.hex_50.Thm_GlobalTheory_HeckeSplitAll_epInf_sq
import Theorems.hex_69.hex_7a.Thm_GlobalTheory_HeckeSplitAll_norm_le_one_of_sub_le
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSplitGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeSplitGen
theorem _root_.solution (σ : E →ₐ[F] E) (N : ℕ) (hN : N ≠ 0) (δ : 𝓞 E) (Δ : 𝓞 F)
    (hΔ : algebraMap F E Δ = δ * δ) (α β : F) (hn : α * α - Δ * (β * β) ≠ 0)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (hg : ∀ v ∉ T, GoodAt N (Δ : F) α β v)
    (hT : ∀ v ∈ T, ∃ e, IsSplitIdemF σ e ∧ e + cAF σ e = algebraMap (AF F) (AEF F E) (epv v)) :
    ∃ g ∈ grpHF σ N,
      (g : AEF F E) = mkE (F := F) (δ : E) (AF F) (pairA F (algebraMap _ _ α) 1) (pairA F (algebraMap _ _ β) 0) ∧
      ((g⁻¹ : (AEF F E)ˣ) : AEF F E) =
        mkE (F := F) (δ : E) (AF F) (pairA F (algebraMap _ _ (α / (α * α - Δ * (β * β)))) 1)
          (pairA F (algebraMap _ _ (-β / (α * α - Δ * (β * β)))) 0) := by
  set n : F := α * α - Δ * (β * β) with hndef
  have hyy : (algebraMap F E α + algebraMap F E β * δ) *
      (algebraMap F E (α / n) + algebraMap F E (-β / n) * δ) = 1 := by
    have h0 : algebraMap F E n ≠ 0 := (map_ne_zero _).2 hn
    have h1 : algebraMap F E n = algebraMap F E α * algebraMap F E α -
        δ * δ * (algebraMap F E β * algebraMap F E β) := by
      rw [hndef, map_sub, map_mul, map_mul, map_mul, hΔ]
    rw [map_div₀, map_div₀, map_neg]
    field_simp
    rw [h1]; ring
  let y : Eˣ := ⟨_, _, hyy, by rw [mul_comm]; exact hyy⟩
  let Y : (AEF F E)ˣ := Units.map (incAF F E).toMonoidHom y
  have hY : Y ∈ grpHF σ N := Subgroup.subset_closure (Or.inl (Or.inl ⟨y, rfl⟩))
  have hY1 : (Y : AEF F E) = mkE (F := F) (δ : E) (AF F) (algebraMap _ _ α) (algebraMap _ _ β) :=
    incAF_eq_mkE _ α β
  have hY2 : ((Y⁻¹ : (AEF F E)ˣ) : AEF F E) =
      mkE (F := F) (δ : E) (AF F) (algebraMap _ _ (α / n)) (algebraMap _ _ (-β / n)) :=
    incAF_eq_mkE _ _ _
  have e1 : ∀ c : F, epInf F * algebraMap _ _ c + (1 - epInf F) = pairA F (algebraMap _ _ c) 1 := fun c => by
    refine Prod.ext ?_ ?_
    · show 1 * algebraMap F (Ainf F) c + (1 - 1) = algebraMap F (Ainf F) c
      ring
    · show 0 * algebraMap F (Af F) c + (1 - 0) = 1
      ring
  have e2 : ∀ c : F, epInf F * algebraMap _ _ c = pairA F (algebraMap _ _ c) 0 := fun c => by
    refine Prod.ext ?_ ?_
    · show 1 * algebraMap F (Ainf F) c = algebraMap F (Ainf F) c
      ring
    · show 0 * algebraMap F (Af F) c = 0
      ring
  have e3 : ∀ (c : F) v, ((1 - epInf F) * algebraMap _ _ c + (1 - (1 - epInf F))).2 v =
      algebraMap F (v.adicCompletion F) c := fun c v => by
    show (1 - 0) * algebraMap F (v.adicCompletion F) c + (1 - (1 - 0)) = _
    ring
  have e4 : ∀ (c : F) v, ((1 - epInf F) * algebraMap _ _ c).2 v = algebraMap F (v.adicCompletion F) c :=
    fun c v => by
    show (1 - 0) * algebraMap F (v.adicCompletion F) c = _
    ring
  have hx : cut (idem_compl (epInf_sq F)) Y ∈ grpHF σ N := by
    refine mem_grpHF_of_good σ N hN δ T hT _ _ _ _ _ (by rw [cut_val, hY1, cut_mkE]) (by rw [cut_inv, hY2, cut_mkE])
      ?_ ?_ fun v hv => ?_
    · show (1 - 1) * algebraMap F (Ainf F) α + (1 - (1 - 1)) = 1
      ring
    · show (1 - 1) * algebraMap F (Ainf F) β = 0
      ring
    · obtain ⟨g1, g2, g3⟩ := hg v hv
      rw [e3, e4, e3, e4, map_div₀, map_div₀, norm_div, norm_div, g3, div_one, div_one, map_neg, norm_neg]
      exact ⟨g1, g2, norm_le_one_of_sub_le (g1.trans (norm_nat_le_one v N)), g2.trans (norm_nat_le_one v N)⟩
  refine ⟨cut (epInf_sq F) Y, ?_, by rw [cut_val, hY1, cut_mkE, e1, e2], by rw [cut_inv, hY2, cut_mkE, e1, e2]⟩
  rw [eq_mul_inv_of_mul_eq (cut_mul (epInf_sq F) Y)]
  exact mul_mem hY (inv_mem hx)
end GlobalTheory.HeckeSplitGen
