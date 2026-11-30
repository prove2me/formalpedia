-- Prove2me | solution 1 for GlobalTheory.AdelicU.nonempty_split_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:40.660269+00:00
-- url     : https://prove2.me/submissions/dc2533b0-de09-4d6f-b5e1-c0a8e0abe726

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Theorems.hex_99.hex_25.Thm_GlobalTheory_AdelicU_splitPrime_comp_ne
import Theorems.hex_27.hex_a6.Thm_GlobalTheory_AdelicU_primesOver_eq_split
import Theorems.hex_fb.hex_81.Thm_GlobalTheory_AdelicU_nonempty_algHom_of_not_isField
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ad.hex_81.Thm_GlobalTheory_SplitPlace_not_isField_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.AdelicU
theorem _root_.solution (h : IsCMExt F E σ) :
    Nonempty (E →ₐ[F] Fv F v) ↔ (v.asIdeal.primesOver (𝓞 E)).ncard = 2 := by
  refine ⟨fun ⟨τ⟩ => ?_, fun hv => ?_⟩
  · rw [primesOver_eq_split h τ, Set.ncard_pair fun e => splitPrime_comp_ne h τ (HeightOneSpectrum.ext e.symm)]
  · obtain ⟨φ⟩ := nonempty_algHom_of_not_isField (K := Fv F v) (by rw [Module.finrank_baseChange, h.2.2.1])
      (GlobalTheory.SplitPlace.not_isField_of_split F E h.2.2.1 v hv)
    exact ⟨(φ.restrictScalars F).comp Algebra.TensorProduct.includeRight⟩
end GlobalTheory.AdelicU
