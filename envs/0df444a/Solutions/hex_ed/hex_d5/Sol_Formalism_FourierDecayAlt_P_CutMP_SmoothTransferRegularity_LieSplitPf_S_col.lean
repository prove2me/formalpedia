-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf.S_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:42:43.916974+00:00
-- url     : https://prove2.me/submissions/f9ccbccd-39af-4313-8969-acc661dea2f2

import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
import Definitions.hex_dd.hex_22.Def_Formalism_PeriodIntegrals_ContinuousExpLie
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Theorems.hex_17.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_hcol
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2e.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_hcol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {s : PI.Mx k r} (hs : s ∈ Formalism.QuantumDeterminants.Sset k r z) (a : Fin r)
    (i : Fin (2 * r + k + 1)) (hai : a.val ≤ i.val) :
    s i (Formalism.QuantumDeterminants.eI k r a) = if i = Formalism.QuantumDeterminants.eI k r a then 1 else 0 := by
  obtain ⟨h, hh, m, hm, rfl⟩ := hs
  have ha := a.2
  rw [Matrix.mul_apply, Finset.sum_eq_single (Formalism.QuantumDeterminants.eI k r a)]
  · rw [hm.2.1 a (Formalism.QuantumDeterminants.eI k r a) le_rfl, if_pos rfl, mul_one]
    exact hcol hh i _ a.2
  · intro l _ hl
    by_cases hal : a.val ≤ l.val
    · rw [hm.2.1 a l hal, if_neg hl, mul_zero]
    · rw [hcol hh i l (by omega), if_neg (by intro e; rw [e] at hai; omega), zero_mul]
  · intro hn; exact absurd (Finset.mem_univ _) hn
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.LieSplitPf
