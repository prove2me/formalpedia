-- Prove2me | solution 1 for GlobalTheory.T.rational_conj_unipotentRadical_isotropic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:14:45.757451+00:00
-- url     : https://prove2.me/submissions/aae532c8-8e92-430e-9484-d87d87b3fd3a

import Mathlib
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalConjUnipotentRadicalIsotropic
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_f1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalConjUnipotentRadicalIsotropicStatement
import Theorems.hex_c1.hex_aa.Thm_GlobalTheory_CuspGeo_naconj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo GlobalTheory.ClassFin
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst), ∀ γ ∈ I.GFset, ∀ W, I.IsIsot W → ∃ W', I.IsIsot W' ∧ ∀ m ∈ I.NA W', γ⁻¹ * m * γ ∈ I.NA W := by
  first | exact @GlobalTheory.CuspGeo.naconj | exact GlobalTheory.CuspGeo.naconj | (intros; apply GlobalTheory.CuspGeo.naconj <;> assumption)
end _root_.GlobalTheory.T
