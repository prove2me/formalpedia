-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KWhit.rel_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:31:51.541384+00:00
-- url     : https://prove2.me/submissions/153147d8-603b-488d-aee6-e8d36deddca2

import Definitions.hex_d6.hex_d4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_ParabolicLowerBlockZero
import Definitions.hex_02.hex_c1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_FrameSignEqHermitianSign
import Theorems.hex_84.hex_14.Thm_PositivityTheory_SiegelWeilFormula_KWhit_rel_sigma_sigma

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
open PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KWhit
theorem _root_.solution (h : Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ) : ∃ η : E, η ≠ 0 ∧ σ η = -η := by
  have hσ := rel_sigma_sigma h
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra hc
    push Not at hc
    have := h.2.1
    let w : InfinitePlace E := Classical.arbitrary _
    have hw : w.IsComplex := NumberField.IsTotallyComplex.isComplex w
    rw [NumberField.InfinitePlace.isComplex_iff] at hw
    apply hw
    rw [NumberField.ComplexEmbedding.isReal_iff]
    ext y
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq, ← Complex.star_def, ← h.2.2.2, hc]
  refine ⟨x - σ x, sub_ne_zero.mpr (Ne.symm hx), ?_⟩
  rw [map_sub, hσ, neg_sub]
end PositivityTheory.SiegelWeilFormula.KWhit
