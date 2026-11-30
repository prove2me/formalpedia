-- Prove2me | solution 1 for GlobalTheory.AdelicU.nonempty_algHom_of_not_isField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:14:19.57993+00:00
-- url     : https://prove2.me/submissions/dd99e59c-bdb8-41dc-b9fb-c7dff289e463

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp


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
theorem _root_.solution {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (h2 : Module.finrank K A = 2) (hf : ¬ IsField A) : Nonempty (A →ₐ[K] K) := by
  haveI : Module.Finite K A := Module.finite_of_finrank_pos (by omega)
  haveI : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by omega)
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have h0 := Ring.ne_bot_of_isMaximal_of_not_isField hm hf
  have h3 := Submodule.finrank_quotient_add_finrank (m.restrictScalars K)
  have h4 : Module.finrank K (m.restrictScalars K) ≠ 0 := fun e =>
    h0 ((Submodule.restrictScalars_eq_bot_iff K A A).1 (Submodule.finrank_eq_zero.1 e))
  haveI : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  have h5 : 0 < Module.finrank K (A ⧸ m) := Module.finrank_pos
  have h6 : Module.finrank K (A ⧸ m) = 1 := by
    change Module.finrank K (A ⧸ m) + _ = _ at h3
    omega
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K (A ⧸ m))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h6)).symm.toAlgHom.comp (Ideal.Quotient.mkₐ K m)⟩
end GlobalTheory.AdelicU
