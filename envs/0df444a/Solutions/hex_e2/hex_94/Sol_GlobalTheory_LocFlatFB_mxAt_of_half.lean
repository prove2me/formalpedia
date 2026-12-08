-- Prove2me | solution 1 for GlobalTheory.LocFlatFB.mxAt_of_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:15:56.462617+00:00
-- url     : https://prove2.me/submissions/d841709d-6f2b-4b47-9e99-8595b80a28a3

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjectiveStatement
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverseStatement
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousCharactersLocallyConstantNonarchLocalF
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiBesselFlatMapFactorIsLocalModel
import Theorems.hex_02.hex_6e.Thm_GlobalTheory_LocFlatFB_infPart_eq_zero
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b0.hex_43.Thm_GlobalTheory_FockCompare_ThetaCont_infPart_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.StepData
noncomputable section
open GlobalTheory GlobalTheory.LocFlatFB
open GlobalTheory.LocFlat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : Place D k)
namespace GlobalTheory.LocFlatFB
theorem _root_.solution {e : AE D} (he : IsSplitIdem D e) {m n : ℕ} {x : Mx D m n}
    (hx : IsHalf e x ∨ IsHalf (cA D e) x) : GlobalTheory.FinPl.MxAt (fun _ => True) x := fun i j =>
  Ideal.mem_inf.2 ⟨RingHom.mem_ker.2 (infPart_eq_zero he (hx.imp (fun h => h i j) fun h => h i j)),
    (Submodule.mem_iInf _).2 fun w => (w.2 trivial).elim⟩
end GlobalTheory.LocFlatFB
