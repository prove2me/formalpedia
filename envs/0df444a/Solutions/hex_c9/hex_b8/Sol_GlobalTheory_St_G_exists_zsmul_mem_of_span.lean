-- Prove2me | solution 1 for GlobalTheory.St.G.exists_zsmul_mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:27:39.696504+00:00
-- url     : https://prove2.me/submissions/c911cf25-fb29-44ba-b5e1-3f660da2db8c

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_9d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntSmulIsIntegral
import Definitions.hex_73.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalSpanOfLatticeAtPlaceEqForAlmostAllPlaces
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_IntSmulIsIntegral_exists_int_smul_mem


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
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.St.G
theorem _root_.solution (M : Submodule (𝓞 E) (Fin n → E))
    (hM : Submodule.span E (M : Set (Fin n → E)) = ⊤) (x : Fin n → E) :
    ∃ c : ℤ, c ≠ 0 ∧ c • x ∈ M := by
  first
  | exact @_root_.GlobalTheory.IntSmulIsIntegral.exists_int_smul_mem
  | exact _root_.GlobalTheory.IntSmulIsIntegral.exists_int_smul_mem
  | (apply _root_.GlobalTheory.IntSmulIsIntegral.exists_int_smul_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.IntSmulIsIntegral.exists_int_smul_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IntSmulIsIntegral.exists_int_smul_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IntSmulIsIntegral.exists_int_smul_mem ..)
end GlobalTheory.St.G
