-- Prove2me | solution 1 for GlobalTheory.KZ.HeckeComm.op_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:46.059619+00:00
-- url     : https://prove2.me/submissions/b28f4239-bdb4-4c42-a0ea-46c88833b4cc

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeLetterPreservesBasisSet
import Definitions.hex_bb.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermiteRightFactorOfPrimeDvdDetStatement
import Definitions.hex_d4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Sl2CoprimeFactorizationUniqueStatement
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeStableCongruenceConjDiamondMatrixStatement
import Definitions.hex_43.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixMulCommModGamma1CapGamma0Statement
import Definitions.hex_bd.hex_60.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularTowerBAdmissibleHeckeCommute
import Theorems.hex_5f.hex_79.Thm_GlobalTheory_KZ_HeckeComm_comm_TT
import Theorems.hex_53.hex_9d.Thm_GlobalTheory_KZ_HeckeComm_comm_TU
import Theorems.hex_b6.hex_bc.Thm_GlobalTheory_KZ_HeckeComm_comm_TD
import Theorems.hex_29.hex_20.Thm_GlobalTheory_KZ_HeckeComm_comm_UD
import Theorems.hex_4b.hex_b3.Thm_GlobalTheory_KZ_HeckeComm_comm_DD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.HeckeComm
open StabHecke
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℤ
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
namespace GlobalTheory.KZ.HeckeComm
theorem _root_.solution (X : Tower Ω ε) (N l : ℕ) [Fact l.Prime] (hN : N ≠ 0) (T T' : Letter) (hT : admitted N l T)
    (hT' : admitted N l T') (b : X.Fn l) (hb : ∀ g ∈ Gam N l, X.act l (g : M₂) b = b) :
    X.op N l T (X.op N l T' b) = X.op N l T' (X.op N l T b) := by
  cases T with
  | T q =>
    cases T' with
    | T q' =>
      by_cases h : q = q'
      · subst h; rfl
      · exact comm_TT X N l q q' hT hT' h b hb
    | U => exact comm_TU X N l q hT b hb
    | D d => exact comm_TD X N l hN q d hT hT' b hb
  | U =>
    cases T' with
    | T q' => exact (comm_TU X N l q' hT' b hb).symm
    | U => rfl
    | D d => exact comm_UD X N l hN d hT' b hb
  | D d =>
    cases T' with
    | T q' => exact (comm_TD X N l hN q' d hT' hT b hb).symm
    | U => exact (comm_UD X N l hN d hT b hb).symm
    | D d' => exact comm_DD X N l hN d d' hT hT' b hb
end GlobalTheory.KZ.HeckeComm
