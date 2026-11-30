-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_GenLeadMinor0NeZero_full_dcfd2d829677
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:24:24.352101+00:00
-- url     : https://prove2.me/submissions/4aaa90ba-30d6-4db8-9856-21909cce71b0

import Mathlib
import Definitions.hex_b0.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ObjectsTied
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Definitions.hex_f4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenMat0FrEqMap
import Theorems.hex_ac.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMat0Fr_eq_map_5091fddf95c9
import Theorems.hex_a1.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_map_d51c9c9c77fb
import Theorems.hex_aa.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_leadMinor_one_403ae60d44b1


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
namespace GenLeadMinor0NeZero
theorem _root_.solution : GenLeadMinor0NeZero.Statement := by
  intro F _ Ψ n j τ a
  rw [genMat0Fr_eq_map, ← leadMinor_map]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n))).2 ?_
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun q : Ψ × Fin n × Fin n => if q.2.1 = q.2.2 then (1 : F) else 0)) h0
  rw [leadMinor_map, map_zero] at h1
  have hP : (MvPolynomial.eval (fun q : Ψ × Fin n × Fin n => if q.2.1 = q.2.2 then (1 : F) else 0)).mapMatrix
      (Matrix.of fun (p q : Fin n) => if (p : ℕ) < j ∧ j ≤ (q : ℕ) then 0 else
        (X (τ, p, q) : MvPolynomial (Ψ × Fin n × Fin n) F)) = 1 := by
    ext p q
    by_cases hc : (p : ℕ) < j ∧ j ≤ (q : ℕ)
    · have hpq : p ≠ q := by
        rintro rfl
        obtain ⟨hc₁, hc₂⟩ := hc
        omega
      simp [hc, hpq]
    · simp [hc, Matrix.one_apply]
  rw [hP, leadMinor_one] at h1
  exact one_ne_zero h1
end GenLeadMinor0NeZero
end GroundTheory.Heights₂.Heights.LowerBoundFree
