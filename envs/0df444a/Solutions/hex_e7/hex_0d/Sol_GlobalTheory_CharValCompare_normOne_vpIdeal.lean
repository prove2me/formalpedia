-- Prove2me | solution 1 for GlobalTheory.CharValCompare.normOne_vpIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:16:00.134567+00:00
-- url     : https://prove2.me/submissions/d303dcaa-7765-4ab7-af02-51e23bb7fb23

import Mathlib
import Definitions.hex_16.hex_7e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ScalarCharacterTwist
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_94.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LiesOverSpanOfNatCastMemHeightOne
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormOneDetIdealTransportedLattice
import Theorems.hex_5a.hex_ec.Thm_GlobalTheory_CharValCompare_star_mem_vpIdeal
import Theorems.hex_05.hex_41.Thm_GlobalTheory_CharValCompare_conjP_conjP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharValCompare
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace GlobalTheory.CharValCompare
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) : NormOne (CharacterValuation.vpIdeal P) := by
  refine ⟨CharacterValuation.vpIdeal (conjPrime₂ P), fun x => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · have := star_mem_vpIdeal h
    rwa [conjP_conjP] at this
  · have := star_mem_vpIdeal h
    rwa [star_star] at this
  · have h0 : (((conjPrime₂ P).asIdeal : FractionalIdeal (𝓞 E)⁰ E)) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 (conjPrime₂ P).ne_bot
    have h1 : ((P.asIdeal : FractionalIdeal (𝓞 E)⁰ E)) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 P.ne_bot
    unfold CharacterValuation.vpIdeal
    rw [conjP_conjP, ← FractionalIdeal.coe_mul, mul_mul_mul_comm, ← mul_inv, mul_comm ((conjPrime₂ P).asIdeal : FractionalIdeal (𝓞 E)⁰ E),
      mul_inv_cancel₀ (mul_ne_zero h1 h0), FractionalIdeal.coe_one]
end GlobalTheory.CharValCompare
