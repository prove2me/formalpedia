-- Prove2me | solution 1 for GlobalTheory.HermAnisConstTerm.exists_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:31.690605+00:00
-- url     : https://prove2.me/submissions/047d39ec-fc7c-4619-a295-afcdbad65ade

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesForm
import Definitions.hex_1e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslate
import Definitions.hex_aa.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTransvectionUnitary
import Theorems.hex_be.hex_78.Thm_GlobalTheory_AdelicU_cm_conj_conj
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.HermAnisConstTerm
open GlobalTheory.UnipMass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HermAnisConstTerm
theorem _root_.solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) : ∃ δ : E, δ ≠ 0 ∧ σ δ = -δ := by
  have hσ := cm_conj_conj h
  obtain ⟨_, hc, _, hconj⟩ := h
  obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
  have hw : w.IsComplex := hc.isComplex w
  rw [InfinitePlace.isComplex_iff] at hw
  have : ∃ x, star (w.embedding x) ≠ w.embedding x := by
    by_contra hne
    push_neg at hne
    exact hw (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => by
      rw [ComplexEmbedding.conjugate_coe_eq]; exact hne x))
  obtain ⟨x, hx⟩ := this
  refine ⟨x - σ x, fun h0 => hx ?_, by rw [map_sub, hσ, neg_sub]⟩
  have : σ x = x := (sub_eq_zero.1 h0).symm
  rw [← hconj, this]
end GlobalTheory.HermAnisConstTerm
