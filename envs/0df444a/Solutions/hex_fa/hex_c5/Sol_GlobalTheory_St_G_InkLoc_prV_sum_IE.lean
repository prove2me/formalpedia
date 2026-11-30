-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.prV_sum_IE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:50.893296+00:00
-- url     : https://prove2.me/submissions/fae86e2f-4907-4142-8bfc-98fafe24562b

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_ec.hex_b7.Thm_Formalism_UG_P_afsplit_prV_IE
import Theorems.hex_55.hex_b5.Thm_Formalism_UG_P_afsplit_prV_IE_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open Formalism.UG.P
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.InkLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution [DecidableEq (HeightOneSpectrum (𝓞 F))] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (u : ∀ v : HeightOneSpectrum (𝓞 F), E ⊗[F] v.adicCompletion F) (w : HeightOneSpectrum (𝓞 F)) (hw : w ∈ S) :
    prV (E := E) w (∑ v ∈ S, afsplitIE v (u v)) = u w := by
  rw [map_sum, Finset.sum_eq_single w]
  · exact afsplit_prV_IE w (u w)
  · intro v _ hvw
    exact afsplit_prV_IE_ne v w (Ne.symm hvw) (u v)
  · intro h
    exact absurd hw h
end GlobalTheory.St.G.InkLoc
