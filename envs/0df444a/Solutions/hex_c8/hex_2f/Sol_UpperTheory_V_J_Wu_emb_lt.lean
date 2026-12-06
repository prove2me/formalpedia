-- Prove2me | solution 1 for UpperTheory.V.J.Wu.emb_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:48:12.643832+00:00
-- url     : https://prove2.me/submissions/729aec99-c865-483e-b8c1-cf7c02df8a34

import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_1c.hex_25.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_ComplY
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_d9.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LinkedUnramifiedChains_ScalarIrreducibility_WtUnit
import Theorems.hex_1f.hex_2f.Thm_UpperTheory_V_J_Wu_emb_val_lt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (j : Emb l w) {x : 𝓞 F} (hx : x ∈ w.asIdeal) :
    ‖j.1 (algebraMap F (w.adicCompletion F) (x : F))‖ < 1 := by
  refine emb_val_lt j ?_
  rw [show algebraMap F (w.adicCompletion F) (x : F) = ((x : F) : w.adicCompletion F) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (w.valuation_lt_one_iff_mem x).2 hx
end UpperTheory.V.J.Wu
