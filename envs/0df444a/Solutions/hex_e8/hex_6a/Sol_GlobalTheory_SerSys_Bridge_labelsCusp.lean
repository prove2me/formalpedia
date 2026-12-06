-- Prove2me | solution 1 for GlobalTheory.SerSys.Bridge.labelsCusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:46:36.847711+00:00
-- url     : https://prove2.me/submissions/5a3ab65b-1b83-4a29-8fa7-cde8046b7898

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_35.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfRootsBarEq
import Definitions.hex_4a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrincipalCongruenceFixedVectorsLeSmoothVectors
import Definitions.hex_a0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharInOfIsCharLab
import Definitions.hex_59.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasLabelOfIsCuspOf
import Theorems.hex_05.hex_ec.Thm_GlobalTheory_SerSys_Bridge_trace_alg
import Theorems.hex_08.hex_55.Thm_GlobalTheory_SerSys_Bridge_tr_eSerC_eq
import Theorems.hex_44.hex_6e.Thm_GlobalTheory_SerSys_Bridge_hasLabel_of_isCuspOf
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys GlobalTheory.SerSys.Bridge
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.GLp.Supp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.TypeLeaf
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.Bridge.factT
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.SerSys.Bridge
theorem _root_.solution (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) :
    TameGen.LabelsCusp (OfLabel.ofLabel L h5 hG) L := fun d τ P hP h0 => by
  obtain ⟨h1, h2⟩ := tr_eSerC_eq L hP.2.1.2.1 (hasLabel_of_isCuspOf L hP)
  rw [← trace_alg] at h1
  exact h2 (h1.symm.trans ((congrArg _ h0).trans (map_zero _)))
end GlobalTheory.SerSys.Bridge
