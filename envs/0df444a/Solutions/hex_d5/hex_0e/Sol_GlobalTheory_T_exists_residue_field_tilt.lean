-- Prove2me | solution 1 for GlobalTheory.T.exists_residue_field_tilt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:32:12.957552+00:00
-- url     : https://prove2.me/submissions/783aaa25-3009-448c-8be4-9262cf0f9abf

import Mathlib
import Definitions.hex_76.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFieldTilt
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFieldTiltStatement
import Theorems.hex_2b.hex_43.Thm_GlobalTheory_TiltResidue_preTilt_onto_algClosed_residue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k p) (r : PreTilt O p →+* k), Function.Surjective r := by
  first | exact @GlobalTheory.TiltResidue.preTilt_onto_algClosed_residue | exact GlobalTheory.TiltResidue.preTilt_onto_algClosed_residue | (intros; apply GlobalTheory.TiltResidue.preTilt_onto_algClosed_residue <;> assumption)
end _root_.GlobalTheory.T
