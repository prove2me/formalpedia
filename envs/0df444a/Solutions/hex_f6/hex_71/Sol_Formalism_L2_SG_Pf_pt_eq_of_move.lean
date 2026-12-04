-- Prove2me | solution 1 for Formalism.L2.SG.Pf.pt_eq_of_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:38:36.316164+00:00
-- url     : https://prove2.me/submissions/4b7b4776-6596-43c0-86c9-f7d3891e508b

import Mathlib
import Definitions.hex_96.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_PairVal
import Definitions.hex_3b.hex_6c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CellBru
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Theorems.hex_b9.hex_32.Thm_Formalism_L2_SG_Pf_pt_eq_of_struct
import Theorems.hex_45.hex_58.Thm_P2M_Formalism_L2_SG_Pf_f__f__7b5b3b4a69a3
import Theorems.hex_4e.hex_fe.Thm_Formalism_L2_SG_Pf_mul_ptMat
import Theorems.hex_d5.hex_25.Thm_Formalism_L2_SG_Pf_ptMat_mul
import Theorems.hex_25.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_pv_ne__b6c2a3989f77
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Field K] {N : ℕ}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (p p' : Point K N) {n m : Matrix (Fin N) (Fin N) K} (hn : IsLoUni n) (hm : IsUpUni m)
    (h : n * ptMat p = ptMat p' * m) : p = p' := by
  have key : ∀ i j, n i (fσ p j) * pv p.1 (fσ p j) = pv p'.1 i * m (fσ p' i) j := fun i j => by
    rw [← mul_ptMat, ← ptMat_mul, h]
  have hle : ∀ i : Fin N, (fσ p' i : ℕ) ≤ (fσ p i : ℕ) := by
    intro i
    have k := key i (fσ p i)
    rw [fσ_fσ, (hn i i).2 rfl, one_mul] at k
    by_contra hlt
    push Not at hlt
    rw [(hm _ _).1 hlt, mul_zero] at k
    exact pv_ne' p i k
  have hsum : ∀ q : Point K N, ∑ i : Fin N, ((fσ q i : Fin N) : ℕ) = ∑ i : Fin N, (i : ℕ) := by
    intro q
    have hinv : Function.Involutive (fσ q) := fσ_fσ q
    exact Equiv.sum_comp hinv.toPerm (fun i : Fin N => (i : ℕ))
  have heq : ∀ i : Fin N, (fσ p' i : ℕ) = (fσ p i : ℕ) := by
    have := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun i _ => hle i)).mp (by rw [hsum, hsum])
    exact fun i => this i (Finset.mem_univ _)
  have heqF : ∀ i, fσ p' i = fσ p i := fun i => Fin.ext (heq i)
  refine pt_eq_of_struct p p' fun i hi => ?_
  have e1 := heq ⟨i, hi⟩
  have k := key ⟨i, hi⟩ (fσ p ⟨i, hi⟩)
  rw [fσ_fσ, (hn _ _).2 rfl, one_mul, heqF, (hm _ _).2 rfl, mul_one] at k
  exact ⟨e1.symm, k⟩
end Formalism.L2.SG.Pf
