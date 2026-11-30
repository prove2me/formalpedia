-- Prove2me | solution 1 for GlobalTheory.TamOne.intLocConj_intLocIncl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:01:54.972114+00:00
-- url     : https://prove2.me/submissions/9018539a-5260-406b-9d5c-4da1a37d0084

import Mathlib
import Definitions.hex_54.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTamagawa
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Theorems.hex_36.hex_21.Thm_GlobalTheory_TamOne_coe_intLocIncl
import Theorems.hex_ba.hex_45.Thm_GlobalTheory_TamOne_coe_intLocConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Matrix GlobalTheory.AdelicU
open scoped TensorProduct
open GlobalTheory GlobalTheory.TamOne
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.TamOne
theorem _root_.solution (v : HeightOneSpectrum (𝓞 (maximalRealSubfield E))) (x : 𝓞 E) :
    intLocConj v (intLocIncl v x) = intLocIncl v (IsCMField.ringOfIntegersComplexConj E x) := by
  apply Subtype.ext
  rw [coe_intLocConj, coe_intLocIncl, coe_intLocIncl, IsCMField.coe_ringOfIntegersComplexConj]
  rfl
end GlobalTheory.TamOne
