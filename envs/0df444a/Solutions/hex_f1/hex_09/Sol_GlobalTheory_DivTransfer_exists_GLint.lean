-- Prove2me | solution 1 for GlobalTheory.DivTransfer.exists_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:18:31.646685+00:00
-- url     : https://prove2.me/submissions/5e1df84a-8b92-41b5-91d6-734d1ceb0667

import Mathlib
import Definitions.hex_cc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStableComplBot
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivAtSelfDualLatticeIffHasElementaryDivisors
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DivTransfer
open scoped Matrix
open Formalism.UG
variable {K : Type} [Field K] {n : ℕ} {O : Subring K}
namespace GlobalTheory.DivTransfer
theorem _root_.solution {g g' : Matrix (Fin n) (Fin n) K} (hg : ∀ i j, g i j ∈ O) (hg' : ∀ i j, g' i j ∈ O)
    (h : g * g' = 1) : ∃ a ∈ GLint (Fin n) O, (a : Matrix (Fin n) (Fin n) K) = g := by
  let G : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨g i j, hg i j⟩
  let G' : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨g' i j, hg' i j⟩
  have e : G * G' = 1 := by
    apply Matrix.map_injective (f := O.subtype) O.subtype_injective
    change (G * G').map O.subtype = (1 : Matrix (Fin n) (Fin n) O).map O.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact h
  exact ⟨_, ⟨⟨G, G', e, mul_eq_one_comm.1 e⟩, rfl⟩, rfl⟩
end GlobalTheory.DivTransfer
