-- Prove2me | Theorems.hex_2a.hex_e1.Thm_GlobalTheory_FlagBasis_GramLift_Z_symm_sub
-- name    : GlobalTheory.FlagBasis.GramLift.Z_symm_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:46:31.410146+00:00
-- url     : https://prove2.me/theorems/2ae17d58-b414-5ba1-aeaf-85cf60cff8b9
-- title:
--   Gram Lift: Z symm sub
-- statement:
--   The Gram Lift construction uses the Z symm sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagBasisLiftGramSignedPermutation.lean#L41-L43

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)

theorem GlobalTheory.FlagBasis.GramLift.Z_symm_sub {x y : VA I} {c : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (h : ZMod' I g (hA I x y - c)) :
    ZMod' I g (hA I y x - sigA I c) := by sorry
