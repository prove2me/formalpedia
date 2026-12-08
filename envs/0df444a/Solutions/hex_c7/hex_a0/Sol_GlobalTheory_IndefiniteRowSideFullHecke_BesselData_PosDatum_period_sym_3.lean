-- Prove2me | solution 3 for GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum.period_sym
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:04:42.823718+00:00
-- url     : https://prove2.me/submissions/77869a38-4c74-451a-b0db-5de42ed1471c

import Mathlib
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BesselData
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem solution (d : BesselDatum A B ι) (ψ μ 𝓕 ν 𝓝 s φ F) :
    (sym d).period ψ μ 𝓕 ν 𝓝 s φ F = d.period ψ μ 𝓕 ν 𝓝 s φ F := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sym; try unfold period; try unfold d.period; first | rfl | ring | abel | norm_num | simp_all | grind)
