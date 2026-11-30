-- Prove2me | solution 1 for GlobalTheory.St.G.InkLoc.prV_supSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:40:11.251973+00:00
-- url     : https://prove2.me/submissions/a58d4974-9904-4859-91ea-4e3c3a0eb634

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_9a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicSpanOfLatticeIffForallPlace
import Definitions.hex_d1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeCarryIffForallPlace
import Definitions.hex_8f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeFrameConditionCharacterLocal
import Theorems.hex_f8.hex_d0.Thm_GlobalTheory_St_G_InkLoc_prV_hR
import Theorems.hex_13.hex_05.Thm_GlobalTheory_St_G_Carry_prVec_mulVec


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
namespace GlobalTheory.St.G.InkLoc
theorem _root_.solution (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) {k : ℕ}
    (b bd : Fin k → Fin n → E ⊗[F] Ad F) (y : GL (Fin n) (E ⊗[F] Ad F)) :
    prV (E := E) v (supSum (hR σ J (Ad F)) b bd y.1) =
      supSum (hR σ J (v.adicCompletion F)) (fun j => prVec v (b j)) (fun j => prVec v (bd j))
        (bc (prV (E := E) v) y).1 := by
  unfold supSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [prV_hR, Carry.prVec_mulVec]
  · exact map_zero _
end GlobalTheory.St.G.InkLoc
