-- Prove2me | solution 1 for P2M_GlobalTheory_NL_GamModX_gam_mod___mod_X_0dfa8e027e08
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:59:54.018773+00:00
-- url     : https://prove2.me/submissions/14b18c0d-d858-4da0-993f-29998ad39f75

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_8c.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionsStdBelowLevelStatement
import Definitions.hex_bf.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionBasisDivisibilityStatement
import Definitions.hex_18.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensityStatement
import Definitions.hex_1b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulOfDvdRepr
import Theorems.hex_f8.hex_9c.Thm_GlobalTheory_NL_GamModX_sub_mem_X_of_val
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GamModX
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (_ : CmpOf D.loc D.locA HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL), let W := (HW l).W K s LL h;
    ∀ T : Lt K LL, IsCrys ((D.loc l).PD K) T.ρ →
      (∀ g : W.Gam, ∀ x ∈ W.N T, W.γD T g x ∈ W.N T) ∧
      (∀ g : W.Gam, ∀ x ∈ W.N T, ∃ y ∈ W.N T, W.γD T g x - x = (letπ : AA K LL) • y) ∧
      ∀ x ∈ W.N T, ∃ y ∈ W.N T, W.γD T W.gam x - x = W.X • y := by
  intro D HW F Cm l _ K s LL h W T hT
  refine ⟨W.N_Γ T, W.N_π T, sub_mem_X_of_val D HW F Cm l K s LL h T hT W.gam ?_⟩
  have hg := W.gam_gen
  rw [(HW l).W_s] at hg
  have hs : ((s - 1 : ℕ) : WithTop ℚ) ≤ (s : WithTop ℚ) := by exact_mod_cast Nat.sub_le s 1
  exact hs.trans hg.ge
