-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:00:11.069565+00:00
-- url     : https://prove2.me/submissions/2f57eed9-467a-404c-b5fc-5efd3e8ba417

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
import Theorems.hex_32.hex_56.Thm_GlobalTheory_St_G_Unimod_coe_baseMap_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_df.Thm_GlobalTheory_SelfDualGenus_isUnit_algebraMap_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution {s : 𝓞 F} (hs : s ∉ v.asIdeal) : ∃ t ∈ intV E v,
    t * inclE (F := F) (v.adicCompletion F) (algebraMap F E (s : F)) = 1 := by
  obtain ⟨t, ht⟩ :=
    (((SelfDualGenus.isUnit_algebraMap_iff v s).2 hs).map (baseMap E v)).exists_left_inv
  exact ⟨t, t.2, by rw [← coe_baseMap_algebraMap]; exact congrArg Subtype.val ht⟩
end GlobalTheory.St.G.Unimod
