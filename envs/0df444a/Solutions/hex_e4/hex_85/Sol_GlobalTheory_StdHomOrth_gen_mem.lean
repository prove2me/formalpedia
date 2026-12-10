-- Prove2me | solution 1 for GlobalTheory.StdHomOrth.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T15:18:15.87402+00:00
-- url     : https://prove2.me/submissions/ef0e3a27-4c7d-4edc-bcd5-8d2ea4761887

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairFiniteAdeleZeroMulPairFiniteAdeleZero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
open NumberField
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StdHomOrth
variable {D : D7}
namespace GlobalTheory.StdHomOrth
theorem _root_.solution {α : Af D.host.F} (hα : α ∈ intAf D.host.F) {x : D.host.E} (hx : IsIntegral ℤ x) :
    ((pairA D.host.F 0 α) ⊗ₜ[D.host.F] x : AE D) ∈ finInt D :=
  AddSubgroup.subset_closure ⟨α, hα, x, hx, rfl⟩
end GlobalTheory.StdHomOrth
