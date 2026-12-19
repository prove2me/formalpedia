-- Prove2me | solution 1 for CVQKD.Energy.weightedDensity_record
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:41.367986+00:00
-- url     : https://prove2.me/submissions/74ccb6ac-3206-46a6-ba23-09a24c9c8e0a

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_31.hex_f1.Def_CVQKD_Energy_RecordedTruncation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_0c.hex_aa.Def_CVQKD_Heterodyne_Covariance
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_59.hex_f9.Def_CVQKD_Heterodyne_RecordedMeasure
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_c9.hex_4d.Def_CVQKD_TraceClass_TraceNormSandwichContinuity
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Specialization to the unchanged honest records X and Y. The established
real isometry `(x,y) ↦ (x,conj y)` supplies both the norm and ordinary-volume
identities. The output is exactly the existing acceptedDensity. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (A : Set (Records n))
    (T : HermitianTC (EveSpace (Occupation (ABModes n)) E)) (z : Records n) :
    weightedDensity (ABModes n) (recordAcceptanceWeight n A) T
      (recordAmplitude n z.1 z.2) = acceptedDensity n A T z := by
  have hz : (recordAmplitudeMeasurableEquiv n).symm (recordAmplitude n z.1 z.2) = z :=
    (recordAmplitudeMeasurableEquiv n).symm_apply_apply z
  by_cases h : z ∈ A
  · simp only [weightedDensity, recordAcceptanceWeight, hz, Set.indicator_of_mem h,
      one_mul, acceptedDensity, rawDensity, ABModes, Fintype.card_prod, Fintype.card_fin,
      mul_comm n 2]
  · simp only [weightedDensity, recordAcceptanceWeight, hz, Set.indicator_of_notMem h,
      zero_mul, zero_smul, acceptedDensity]
