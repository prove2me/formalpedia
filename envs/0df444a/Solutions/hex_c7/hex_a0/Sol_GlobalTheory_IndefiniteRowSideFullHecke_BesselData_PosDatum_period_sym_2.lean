-- Prove2me | solution 2 for GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum.period_sym
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:24.356784+00:00
-- url     : https://prove2.me/submissions/e4fe3b67-e0ce-4055-b90e-485159562621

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
