-- Prove2me | solution 1 for CVQKD.Heterodyne.integral_recorded_opticalAmplitude_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:08.506014+00:00
-- url     : https://prove2.me/submissions/8c3fb267-07b6-45ba-8442-9f87afbbde31

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_4b.hex_d4.Def_CVQKD_Heterodyne_Resolution
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-!
# Ordinary volume for the two honest optical records

The displayed records are `(x,y)`, while the optical amplitude is `(x,conj y)`.
This change of variables is an actual real Hilbert isometry after replacing
the product norm by its `L²` norm. Its Jacobian is therefore exactly one.
-/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Heterodyne
open CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (v : Space (ABModes n)) :
    (∫ z : Outcome n × Outcome n,
      ‖opticalAmplitude v (recordAmplitude n z.1 z.2)‖ ^ 2 ∂volume.prod volume) =
        Real.pi ^ (2 * n) * ‖v‖ ^ 2 := by
  rw [(recordAmplitude_measurePreserving n).integral_comp
    (recordAmplitudeMeasurableEquiv n).measurableEmbedding
    (fun α => ‖opticalAmplitude v α‖ ^ 2), integral_opticalAmplitude_norm_sq_volume]
  simp only [ABModes, Fintype.card_prod, Fintype.card_fin, mul_comm n 2]
