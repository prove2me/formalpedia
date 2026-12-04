-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_level_completionEmbedding_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:11:41.148551+00:00
-- url     : https://prove2.me/submissions/c2c4045a-5832-4df0-868a-682a7096528b

import Mathlib
import Definitions.hex_a9.hex_bb.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_LiesOver
import Definitions.hex_24.hex_45.Def_GroundTheory_LocalFields_ExtensionsOfDegree
import Definitions.hex_de.hex_e2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_ApplyCompletionEmbeddingOfLocalDecompHomEqOne
import Theorems.hex_0e.hex_08.Thm_GroundTheory_ProfCoh_exists_norm_coeff_le
import Theorems.hex_da.hex_ba.Thm_GroundTheory_ProfCoh_norm_coeff_scaleRoots_le_one
import Theorems.hex_68.hex_23.Thm_GroundTheory_ProfCoh_exists_adjoin_eq_of_dense
import Theorems.hex_03.hex_73.Thm_GroundTheory_ProfCoh_exists_norm_algebraMap_lt
import Theorems.hex_92.hex_4a.Thm_GroundTheory_ProfCoh_minpoly_algebraMap_mul
import Theorems.hex_8e.hex_59.Thm_P2M_GroundTheory_ProfCoh_exists___eq_of_aeval_eq_zero_8106fcfacae6
import Theorems.hex_b3.hex_45.Thm_GroundTheory_ProfCoh_exists_level_mem
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open Polynomial IsDedekindDomain NumberField IntermediateField GroundTheory.Global GroundTheory.Global.SemiLocal
  FiniteSubfield
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : HeightOneSpectrum (𝓞 K.1)}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure (v.adicCompletion K.1))
attribute [local instance] nontriviallyNormedFieldAdicCompletion
namespace GroundTheory.ProfCoh
theorem _root_.solution (α : AlgebraicClosure (v.adicCompletion K.1)) :
    ∃ (p : GLevel K) (y : (placeOfEmbedding ι p.1).1.adicCompletion p.1.1),
      completionEmbedding ι p.1 y = α := by
  have hint : ∀ x : AlgebraicClosure (v.adicCompletion K.1), IsIntegral (v.adicCompletion K.1) x :=
    fun x ↦ Algebra.IsIntegral.isIntegral x

  obtain ⟨M, hM, haM⟩ := exists_norm_coeff_le (minpoly (v.adicCompletion K.1) α)
  obtain ⟨c, hc0, hcM⟩ := exists_norm_algebraMap_lt (v := v) (ε := M⁻¹) (by positivity)
  have hc'0 : algebraMap K.1 (v.adicCompletion K.1) c ≠ 0 := norm_pos_iff.1 hc0
  have hfc := norm_coeff_scaleRoots_le_one (minpoly.monic (hint α)) hM haM hcM.le
  rw [← minpoly_algebraMap_mul hc'0 α] at hfc

  obtain ⟨g₀, hg₀m, β, hβ, α', hα', hadj⟩ := exists_adjoin_eq_of_dense
    (HeightOneSpectrum.denseRange_algebraMap K.1 v) (minpoly.monic (hint _))
    (minpoly.irreducible (hint _)) (minpoly.irreducible (hint _)).separable hfc
    (minpoly.natDegree_pos (hint _))
    (AlgebraicClosure (v.adicCompletion K.1))

  obtain ⟨r, hr⟩ := exists_ι_eq_of_aeval_eq_zero ι hg₀m.ne_zero hβ
  obtain ⟨p, hrp⟩ := exists_level_mem (K := K) r
  have hβmem : β ∈ (completionEmbedding ι p.1).fieldRange :=
    ⟨algebraMap p.1.1 _ ⟨r, hrp⟩, (completionEmbedding_algebraMap ι p.1 ⟨r, hrp⟩).trans hr⟩
  have hα'mem : α' ∈ (completionEmbedding ι p.1).fieldRange := by
    have : (v.adicCompletion K.1)⟮α'⟯ ≤ (completionEmbedding ι p.1).fieldRange := by
      rw [hadj, adjoin_simple_le_iff]
      exact hβmem
    exact this (mem_adjoin_simple_self _ α')
  obtain ⟨y', hy'⟩ := hα'mem

  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (hint _).isAlgebraic hα'
  refine ⟨p, algebraMap (v.adicCompletion K.1) _ (algebraMap K.1 (v.adicCompletion K.1) c)⁻¹ *
    (localDecompHom ι p.1 σ • y'), ?_⟩
  have e1 : completionEmbedding ι p.1 (localDecompHom ι p.1 σ • y') =
      algebraMap (v.adicCompletion K.1) _ (algebraMap K.1 (v.adicCompletion K.1) c) * α := by
    rw [completionEmbedding_smul]
    exact (congrArg σ hy').trans hσ
  have e2 := (completionEmbedding ι p.1).commutes (algebraMap K.1 (v.adicCompletion K.1) c)⁻¹
  refine ((map_mul (completionEmbedding ι p.1) _ _).trans ?_)
  rw [e1, e2, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc'0, map_one, one_mul]
end GroundTheory.ProfCoh
