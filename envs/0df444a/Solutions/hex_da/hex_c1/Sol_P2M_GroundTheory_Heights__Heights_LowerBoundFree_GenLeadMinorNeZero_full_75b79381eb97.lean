-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_GenLeadMinorNeZero_full_75b79381eb97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:27.603905+00:00
-- url     : https://prove2.me/submissions/77f1d3b4-6160-4d71-983a-a454bf324d57

import Mathlib
import Definitions.hex_3b.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGenLeadMinorNeZero
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Theorems.hex_a1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb
import Theorems.hex_aa.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_one_403ae60d44b1
import Theorems.hex_56.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMatFr_eq_map_f711553eac4a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GenLeadMinorNeZero
theorem _root_.solution : GenLeadMinorNeZero.Statement := by
  intro F _ Ψ n τ a
  rw [genMatFr_eq_map, ← leadMinor_map]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n))).2 ?_
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun q : Ψ × Fin n × Fin n => if q.2.1 = q.2.2 then (1 : F) else 0)) h0
  rw [leadMinor_map, map_zero] at h1
  have hP : (MvPolynomial.eval (fun q : Ψ × Fin n × Fin n => if q.2.1 = q.2.2 then (1 : F) else 0)).mapMatrix
      (Matrix.of fun i j => (X (τ, i, j) : MvPolynomial (Ψ × Fin n × Fin n) F)) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  rw [hP, leadMinor_one] at h1
  exact one_ne_zero h1
end GenLeadMinorNeZero
end GroundTheory.Heights₂.Heights.LowerBoundFree
