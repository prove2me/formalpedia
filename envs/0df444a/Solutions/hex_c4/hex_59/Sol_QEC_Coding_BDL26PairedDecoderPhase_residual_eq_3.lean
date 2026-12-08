-- Prove2me | solution 3 for QEC.Coding.BDL26PairedDecoderPhase.residual_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:43:32.734533+00:00
-- url     : https://prove2.me/submissions/c669cdb0-3d4c-4f95-b25f-0246a25312ef

import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Definitions.hex_99.hex_d9.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_SectorTranslation
import Definitions.hex_47.hex_6e.Def_QEC_Coding_Stabilizer_GoodSyndromeProtectedSector
import Definitions.hex_08.hex_30.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderPhase
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26PairedDecoderPhase
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_27
attribute [local instance] QEC.Coding.BDL26PairedDecoderPhase._p2m_local_instance_6635fd3be7_28
theorem solution (s : Visible S n) (E : Binary (Physical S (n + 2))) :
    residual S n s E = binaryMul (correction S n (translation S n E s))
      (binaryMul E (correction S n s)) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold residual; try unfold binaryMul; try unfold correction; first | rfl | ring | abel | norm_num | simp_all | grind)
