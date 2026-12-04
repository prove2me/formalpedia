-- Prove2me | solution 1 for GlobalTheory.HeckeNormal.form_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:17:20.942576+00:00
-- url     : https://prove2.me/submissions/f66ade1d-8451-49c1-ad35-18655ac102fa

import Mathlib
import Definitions.hex_c4.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitsLiftSpec
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_3e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeDoubleCosetOperatorsStandardFacts
import Definitions.hex_6f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantHermitianWeightForm
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Definitions.hex_fd.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceDoubleCosetOperatorSemisimpleTypeSpace
import Theorems.hex_e3.hex_96.Thm_GlobalTheory_HeckeNormal_rt_mem_all
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_CuspRep_RankOne_rt_rt
import Theorems.hex_3a.hex_ac.Thm_GlobalTheory_HeckeStdFacts_rt_rt
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open Formalism.L2.Fam.NPC Formalism.L2.Fam.NPC.BaseC GlobalTheory.HeckeLocN
noncomputable section
open GlobalTheory GlobalTheory.HeckeNormal
open GlobalTheory.HeckeStdFacts GlobalTheory.CoefDuty
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.HeckeNormal
theorem _root_.solution {a : NG.AlgWt L n} {B : (GAf L n → a.W) →ₗ⋆[ℂ] (GAf L n → a.W) →ₗ[ℂ] ℂ} (hB : IsPetersson a B)
    {v : HeightOneSpectrum (𝓞 L⁺)} {α : GAf L n} {R : Finset (GAf L n)} (h : IsReps v α R)
    {f g : GAf L n → a.W} (hf : f ∈ sph a v) (hg : g ∈ sph a v) :
    B (∑ γ ∈ R, NG.rt L n γ f) g = R.card * B f (NG.rt L n α⁻¹ g) := by
  rw [map_sum, LinearMap.sum_apply, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  obtain ⟨k₁, h₁, k₂, h₂, rfl⟩ := h.1 γ hγ
  have e : g = NG.rt L n (k₁ * α) (NG.rt L n α⁻¹ g) := by
    rw [rt_rt, mul_inv_cancel_right, hg.2 k₁ h₁]
  rw [← rt_rt, hf.2 k₂ h₂]
  conv_lhs => rw [e]
  exact (hB f hf.1 _ (rt_mem_all α⁻¹ hg.1)).2.2 _
end GlobalTheory.HeckeNormal
