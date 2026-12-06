-- Prove2me | solution 1 for UpperTheory.V.J.Wu.emb_lt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:54:55.449494+00:00
-- url     : https://prove2.me/submissions/c80ae9c7-cf15-435a-9747-6758387a889c

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_d9.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_WtUnit
import Theorems.hex_cf.hex_33.Thm_UpperTheory_V_J_Wu_norm_int_le_one
import Theorems.hex_c8.hex_2f.Thm_UpperTheory_V_J_Wu_emb_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.W
open UpperTheory UpperTheory.V UpperTheory.V.J UpperTheory.V.J.Wu
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime] {w : Plc F}
namespace UpperTheory.V.J.Wu
theorem _root_.solution (j : Emb l w) (x : 𝓞 F) :
    ‖j.1 (algebraMap F (w.adicCompletion F) (x : F))‖ < 1 ↔ x ∈ w.asIdeal := by
  refine ⟨fun h => ?_, emb_lt j⟩
  by_contra hx
  obtain ⟨y, i, hi, e⟩ := w.isMaximal.exists_inv hx
  let c : F →+* Qbar l := j.1.comp (algebraMap F (w.adicCompletion F))
  have h1 : ‖c ((y : F) * (x : F))‖ < 1 := by
    rw [map_mul, norm_mul]
    calc ‖c y‖ * ‖c x‖ ≤ 1 * ‖c x‖ := by
          gcongr
          exact norm_int_le_one c y
      _ < 1 := by
          rw [one_mul]
          exact h
  have h2 : ‖c (i : F)‖ < 1 := emb_lt j hi
  have e' : c ((y : F) * (x : F)) + c (i : F) = 1 := by
    rw [← map_add, ← map_one c]
    congr 1
    exact_mod_cast congrArg (fun t : 𝓞 F => (t : F)) e
  have h3 := IsUltrametricDist.norm_add_le_max (c ((y : F) * (x : F))) (c (i : F))
  rw [e', norm_one] at h3
  exact absurd h3 (not_le.2 (max_lt h1 h2))
end UpperTheory.V.J.Wu
