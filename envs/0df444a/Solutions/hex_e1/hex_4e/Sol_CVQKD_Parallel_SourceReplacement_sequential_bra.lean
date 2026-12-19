-- Prove2me | solution 1 for CVQKD.Parallel.SourceReplacement.sequential_bra
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:45.176456+00:00
-- url     : https://prove2.me/submissions/3afe138b-50c3-427c-9474-896d497f8075

import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Full occupation regrouping and the action of an arbitrary bounded block map
on the transmitted subsystem. No finite occupation projection is used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.Components CVQKD.TraceClass
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (n : ℕ) (α β : Outcome n)
    (ψ : EveSpace (Occupation (ABModes n)) E) :
    eveBra (opticalCoherent β) (eveBra (opticalCoherent α) (abEveSplit n ψ)) =
      eveBra (opticalCoherent (packAB n α β)) ψ := by
  apply ext_inner_left ℂ
  intro e
  simp only [eveBra, ContinuousLinearMap.adjoint_inner_right, eveKet_apply]
  rw [← abEveSplit_optical_product]
  exact (abEveSplit (E := E) n).inner_map_map _ _
