-- Prove2me | solution 1 for PositivityTheory.LocInh.tiedA_graded_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:44.118147+00:00
-- url     : https://prove2.me/submissions/cdd1b2d9-74c7-4c36-94eb-34f42f0e4657

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
import Theorems.hex_4f.hex_ed.Thm_PositivityTheory_LocInh_tiedA_grMap_mem
import Theorems.hex_f7.hex_c2.Thm_GroundTheory_PAdicHodge_cpTwistRep_invariants_eq_bot
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}
variable (K : IntermediateField ℚ_[l] (PadicAlgCl l))
variable [FiniteDimensional ℚ_[l] K]
namespace PositivityTheory.LocInh
theorem _root_.solution {i : ℤ} (hi : i ≠ 0) {x : Per6.BdR l}
    (hxi : x ∈ IsPerfectoidField.fil ℂ_[l] l i)
    (hx : ∀ σ : Gal(PadicAlgCl l/K), σ • x - x ∈ IsPerfectoidField.fil ℂ_[l] l (i + 1)) :
    x ∈ IsPerfectoidField.fil ℂ_[l] l (i + 1) := by
  have h := tiedA_grMap_mem K ⟨x, hxi⟩ hx
  rw [cpTwistRep_invariants_eq_bot K hi, Submodule.mem_bot] at h
  exact (IsPerfectoidField.grMap_eq_zero_iff maximalIdeal_eq_span_tBdR ⟨x, hxi⟩).1 h
end PositivityTheory.LocInh
