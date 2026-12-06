-- Prove2me | solution 1 for GlobalTheory.T.definiteUnitary_realApprox_and_finite_infinite_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:59:22.328099+00:00
-- url     : https://prove2.me/submissions/24e6b223-5545-4612-86b1-18ee572e4b3d

import Mathlib
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_03.hex_66.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplitStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_50.hex_80.Thm_GlobalTheory_UnitarySplit_dense_and_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open scoped Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), Dense ((ratU E n : Set (UA E n)) * (finU E n : Set (UA E n))) ∧ Dense {k : infU E n | ∃ γ ∈ ratU E n, cInf k.1 = cInf γ} ∧ (∀ k : infU E n, ∀ g ∈ finU E n, k.1 * g = g * k.1) ∧ ∃ (a : UA E n →* finU E n) (b : UA E n →* infU E n), Continuous a ∧ Continuous b ∧ (∀ x, x = (a x).1 * (b x).1) ∧ ∀ (g : finU E n) (k : infU E n), a (g.1 * k.1) = g ∧ b (g.1 * k.1) = k := by
  first | exact @GlobalTheory.UnitarySplit.dense_and_split | exact GlobalTheory.UnitarySplit.dense_and_split | (intros; apply GlobalTheory.UnitarySplit.dense_and_split <;> assumption)
end _root_.GlobalTheory.T
