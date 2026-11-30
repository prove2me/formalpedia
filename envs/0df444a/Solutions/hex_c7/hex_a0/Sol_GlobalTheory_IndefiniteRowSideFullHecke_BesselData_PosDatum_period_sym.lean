-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum.period_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:15.772933+00:00
-- url     : https://prove2.me/submissions/85a18f8a-9546-42ed-b1c8-cd2c8151b28d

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
namespace GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum
theorem _root_.solution (d : BesselDatum A B ι) (ψ μ 𝓕 ν 𝓝 s φ F) :
    (sym d).period ψ μ 𝓕 ν 𝓝 s φ F = d.period ψ μ 𝓕 ν 𝓝 s φ F := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.BesselData.PosDatum
