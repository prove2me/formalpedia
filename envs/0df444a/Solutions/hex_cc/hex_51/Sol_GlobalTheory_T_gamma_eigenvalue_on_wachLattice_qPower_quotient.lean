-- Prove2me | solution 1 for GlobalTheory.T.gamma_eigenvalue_on_wachLattice_qPower_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:01:35.599234+00:00
-- url     : https://prove2.me/submissions/94199f76-666f-4c1f-80df-9d21ff0567e7

import Mathlib
import Definitions.hex_41.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaEigenvalueOnWachLatticeQPowerQuotient
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_5f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaEigenvalueOnWachLatticeQPowerQuotientStatement
import Theorems.hex_82.hex_ac.Thm_GlobalTheory_NL_IntegralScalarUnits_occ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l) (h : Good K s LL), let W := (HW l).W K s LL h; ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ → ∀ y : ℕ, 1 ≤ y → ∀ a ∈ Jumps (PD := (D.loc l).PD K) T, ∀ j : ℕ, 1 ≤ j → j ≤ y → ∃ x ∈ invN W T (W.Q ^ y), x ∉ W.N T ∧ W.γ T x - (((uU W ^ (-(a + j)) : (↥(OL LL))ˣ) : ↥(OL LL))) • x ∈ W.N T := by
  first | exact @GlobalTheory.NL.IntegralScalarUnits.occ | exact GlobalTheory.NL.IntegralScalarUnits.occ | (intros; apply GlobalTheory.NL.IntegralScalarUnits.occ <;> assumption)
end _root_.GlobalTheory.T
