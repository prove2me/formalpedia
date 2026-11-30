-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_residue_system_finiteAdeles_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:46:00.982783+00:00
-- url     : https://prove2.me/submissions/1056d0cd-aba1-4967-93a1-1c67d5316f9d

import Mathlib
import Definitions.hex_de.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesMod
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Theorems.hex_b1.hex_24.Thm_GlobalTheory_CMVal_LatEnt_Res_exists_residues


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (N : ℕ), 0 < N → ∃ R : Finset (Af E), (∀ a ∈ R, ∀ w, Valued.v (a w) ≤ 1) ∧ ∀ z : Af E, (∀ w, Valued.v (z w) ≤ 1) → ∃! a, a ∈ R ∧ ∀ w, Valued.v (z w - a w) ≤ radN E N w := by
  first | exact @GlobalTheory.CMVal.LatEnt.Res.exists_residues | exact GlobalTheory.CMVal.LatEnt.Res.exists_residues | (intros; apply GlobalTheory.CMVal.LatEnt.Res.exists_residues <;> assumption)
end _root_.GlobalTheory.T
