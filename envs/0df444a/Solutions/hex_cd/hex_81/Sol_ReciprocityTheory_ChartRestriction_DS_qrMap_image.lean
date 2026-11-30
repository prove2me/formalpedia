-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrMap_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:44:52.039033+00:00
-- url     : https://prove2.me/submissions/aab36d87-92d8-4573-b1a8-d80d757ed269

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Theorems.hex_a3.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_Jm_one
import Theorems.hex_bf.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_unitary
import Theorems.hex_fe.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_det_ne
import Theorems.hex_61.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution :
    qrMap '' (Set.univ ×ˢ triPos N) = {Z : Fin N → Fin N → ℂ | (Matrix.of Z).det ≠ 0} := by
  ext Z
  constructor
  · rintro ⟨⟨k, t⟩, ⟨-, ht⟩, rfl⟩
    show (toM k * upMat t).det ≠ 0
    rw [Matrix.det_mul]
    refine mul_ne_zero ?_ (qrA_upMat_det_ne t ht)
    intro h0
    have e := congrArg Matrix.det (qrA_unitary k)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at e
    exact zero_ne_one e
  · intro hZ
    obtain ⟨Q, t, hQ, ht, hQt⟩ := qrA_exists (Matrix.of Z) hZ
    refine ⟨(⟨⟨Q, Qᴴ, mul_eq_one_comm.1 hQ, hQ⟩, ?_⟩, t), ⟨Set.mem_univ _, ht⟩, ?_⟩
    · show Qᴴ * Jm (fun _ : Fin N => true) * Q = Jm (fun _ : Fin N => true)
      rw [qrA_Jm_one, Matrix.mul_one]
      exact hQ
    · show Matrix.of.symm (Q * upMat t) = Z
      rw [hQt]
      rfl
end ReciprocityTheory.ChartRestriction.DS
