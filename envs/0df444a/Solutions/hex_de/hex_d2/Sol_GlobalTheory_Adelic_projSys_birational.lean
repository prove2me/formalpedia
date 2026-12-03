-- Prove2me | solution 1 for GlobalTheory.Adelic.projSys.birational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:00:39.394185+00:00
-- url     : https://prove2.me/submissions/ca7604f8-e739-4373-954c-f079601c4b69

import Mathlib
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Theorems.hex_72.hex_0a.Thm_P2M_GlobalTheory_Adelic_projSys_algebra__eq_ad6fee4cbd79
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_7e.hex_af.Thm_GlobalTheory_Adelic_projSys_valR_resPt
import Theorems.hex_73.hex_37.Thm_GlobalTheory_Adelic_LinSys_exists_frame_change
import Theorems.hex_82.hex_cb.Thm_GlobalTheory_Adelic_LinSys_valR_algebraMap
import Theorems.hex_3a.hex_55.Thm_GlobalTheory_Adelic_le_iff_ptOf_mem
import Theorems.hex_52.hex_84.Thm_GlobalTheory_Adelic_ptOf_resPt
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_e6.hex_66.Thm_GlobalTheory_Points_valR_one
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_ProjSpace_aeval_ratio_surjective
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k] (M : ℕ)
open GlobalTheory.Adelic.projSys
namespace GlobalTheory.Adelic.projSys
theorem _root_.solution : (projSys k M).Birational := by
  refine ⟨gen k M, ?_, eq_top_iff.2 fun r _ => ?_⟩
  · exact Set.eq_univ_of_forall fun x => (ProjectiveSpectrum.le_iff_mem_closure _ _ x).1
      (show ⊥ ≤ x.asHomogeneousIdeal from bot_le)
  have hx : ptOf (resPt (gen k M)) ∈ chart k M 0 := by rw [ptOf_resPt]; exact gen_mem k M 0
  have hx' := (le_iff_ptOf_mem _ _).2 hx
  obtain ⟨c, hc, h, -⟩ := (projSys k M).exists_frame_change (resPt (gen k M)) (0 : Fin (M + 1)) hx
  have key : ∀ f : Γ(PSpace k M, chart k M 0),
      valR (resPt (gen k M)) _ f ∈ (projSys k M).ratioField (resPt (gen k M)) := fun f => by
    obtain ⟨p, rfl⟩ := aeval_ratio_surjective k M 0 f
    induction p using MvPolynomial.induction_on with
    | C a =>
      refine Subfield.subset_closure (Or.inl ⟨a, ?_⟩)
      rw [algHom_C, ← resG_algebraMap le_top, ← algebraΓ_eq]
      exact ((valR_res _ le_top hx' _).trans ((projSys k M).valR_algebraMap _ a)).symm
    | add p q hp hq => rw [map_add, valR_add _ _ hx']; exact add_mem hp hq
    | mul_X p j hp =>
      rw [map_mul, valR_mul _ _ hx', aeval_X]
      refine mul_mem hp (Subfield.subset_closure (Or.inr ⟨j, (0 : Fin (M + 1)), ?_⟩))
      have h0 : 1 = c * (projSys k M).coords (resPt (gen k M)) (0 : Fin (M + 1)) :=
        (valR_one _ _ hx').symm.trans ((congrArg _ (ratioOn_self (hi := le_rfl)).symm).trans (h (coord k M 0)))
      rw [← mul_div_mul_left _ _ hc, ← h0, div_one]
      exact h (coord k M j)
  obtain ⟨t, rfl⟩ := (PSpace k M).residue_surjective _ r
  let := (PSpace k M).presheaf.algebra_section_stalk (U := chart k M 0) ⟨gen k M, gen_mem k M 0⟩
  have := (isAffineOpen_chart k M 0).isLocalization_stalk ⟨gen k M, gen_mem k M 0⟩
  obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj
    ((isAffineOpen_chart k M 0).primeIdealOf ⟨gen k M, gen_mem k M 0⟩).asIdeal.primeCompl t
  have hs := (IsLocalization.map_units ((PSpace k M).presheaf.stalk (gen k M)) s).map
    ((PSpace k M).residue (gen k M)).hom
  have e' := congrArg ((PSpace k M).residue (gen k M)).hom e
  rw [map_mul, ← eq_div_iff hs.ne_zero] at e'
  have ha := key a
  have hb := key s
  rw [valR_resPt _ _ (gen_mem k M 0)] at ha hb
  exact e' ▸ div_mem ha hb
end GlobalTheory.Adelic.projSys
