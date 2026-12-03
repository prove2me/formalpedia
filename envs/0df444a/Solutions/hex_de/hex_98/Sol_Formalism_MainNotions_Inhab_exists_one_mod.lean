-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.exists_one_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:01:13.922516+00:00
-- url     : https://prove2.me/submissions/9bba59a2-f654-48aa-b93d-61f18848b343

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (M N : ℕ) (hM : M ≠ 0) : ∃ g : ℕ, N < g ∧ g.Prime ∧ g ≡ 1 [MOD M] := by
  obtain ⟨g, h1, h2, h3⟩ := Nat.forall_exists_prime_gt_and_modEq N (q := M) (a := 1) hM (Nat.coprime_one_left M)
  exact ⟨g, h1, h2, h3⟩
end Formalism.MainNotions.Inhab
