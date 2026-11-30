-- Prove2me | solution 1 for QEC.Coding.BDL26LogicalDefectProtection.maximal_protection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-12T00:28:51.068882+00:00
-- url     : https://prove2.me/submissions/9c9d360c-cd1a-44bb-8e51-e7d3930127f3

import Definitions.hex_77.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_PairedDecoderChannel
import Definitions.hex_32.hex_07.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDimension
import Definitions.hex_17.hex_f8.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_BoundedRateDavies
import Definitions.hex_ae.hex_7a.Def_QEC_Coding_Core_Duality
import Definitions.hex_48.hex_8a.Def_QEC_Coding_FiniteAlternatingConstruction_CSSHamiltonian_LogicalDefectProtection
import Theorems.hex_b4.hex_2d.Thm_QEC_Coding_BDL26LogicalDefectProtection_selection_protected_iff
import Theorems.hex_3c.hex_10.Thm_QEC_Coding_BDL26LogicalDefectProtection_maximal_product_iff
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LogicalDefectProtection
open Classical Semantics PauliSymplectic BDL26FiniteTannerSquare
open BDL26CSSHamiltonian BDL26PairedDecoderPhase BDL26TransposedStoppedDecoder
open StabilizerCode.DecoderDressedLogical
open scoped BigOperators
variable (S : OddScale) (n : Nat)
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_23
attribute [local instance] QEC.Coding.BDL26LogicalDefectProtection._p2m_local_instance_6c2d909602_24
namespace QEC.Coding.BDL26LogicalDefectProtection
theorem _root_.solution (A : Finset (Visible S n)) :
    Protects S n A ↔ BDL26TwoSectorBadProjector.selected S (n+2) A * protectedProjector S n =
      BDL26TwoSectorBadProjector.selected S (n+2) A :=
  (selection_protected_iff S n A).trans (maximal_product_iff S n A).symm
end QEC.Coding.BDL26LogicalDefectProtection
