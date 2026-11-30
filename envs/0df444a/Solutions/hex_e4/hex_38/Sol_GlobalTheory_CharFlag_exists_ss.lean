-- Prove2me | solution 1 for GlobalTheory.CharFlag.exists_ss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:21.885726+00:00
-- url     : https://prove2.me/submissions/5ae9d4b3-9bc3-4532-832a-050f1eb840e2

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_CharFlag_ss_of_compl
import Theorems.hex_f0.hex_14.Thm_GlobalTheory_SemisimplificationCharpoly_charpoly_eq
import Theorems.hex_91.hex_77.Thm_P2M_GlobalTheory_Proof_exists_semisimplification__exists_isSemisimplificationOf_b2e4cdd9bcc8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]
namespace GlobalTheory.CharFlag
theorem _root_.solution [FiniteDimensional k V] (π : Representation k Γ V) :
    ∃ σ : Representation k Γ V, IsSemisimpleModule (MonoidAlgebra k Γ) σ.asModule ∧
      ∀ g, LinearMap.charpoly (σ g) = LinearMap.charpoly (π g) := by
  obtain ⟨σ, hσ⟩ := GlobalTheory.Proof.exists_semisimplification'.exists_isSemisimplificationOf π
  exact ⟨σ, ss_of_compl σ fun W hW => hσ.1 W hW, GlobalTheory.SemisimplificationCharpoly.charpoly_eq σ π hσ⟩
end GlobalTheory.CharFlag
