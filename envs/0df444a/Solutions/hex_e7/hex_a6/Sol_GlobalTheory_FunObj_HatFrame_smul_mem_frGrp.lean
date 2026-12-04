-- Prove2me | solution 1 for GlobalTheory.FunObj.HatFrame.smul_mem_frGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:26.798489+00:00
-- url     : https://prove2.me/submissions/7afa7f97-267c-407d-aca7-28c37c06823b

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Matrix TensorProduct NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.L2.DIV GlobalTheory.NormSum.AdLattice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => Formalism.L2.Herm.intAf F E
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.FunObj.HatFrame
theorem _root_.solution (β : GL (Fin n) 𝒜) (β' : GL (Fin m) 𝒜) {I : Ideal 𝒮} {s : 𝒮} (hs : s ∈ I)
    {w : Matrix (Fin m) (Fin n) 𝒜} (hw : ∀ i j, HMul.hMul (HMul.hMul (β'⁻¹).val w) β.val i j ∈ 𝒮) :
    (s : 𝒜) • w ∈ frGrp β β' I := by
  intro i j
  refine ⟨s * ⟨_, hw i j⟩, Ideal.mul_mem_right _ _ hs, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Subring.coe_mul]
end GlobalTheory.FunObj.HatFrame
