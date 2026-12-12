-- Prove2me | solution 1 for GlobalTheory.FinPl.PutIn.HalfOff.tens_modul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:00.463871+00:00
-- url     : https://prove2.me/submissions/63e6b6f5-2d21-4ace-8a90-84fb67fbb218

import Mathlib
import Definitions.hex_a6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PrOfMulEqZero
import Definitions.hex_0e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfTensorOrthogonalIdempotentsStatement
import Definitions.hex_32.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelCompIdempotentSplitTensor
import Theorems.hex_40.hex_1b.Thm_GlobalTheory_FinPl_PutIn_HalfOff_half_smul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_32.hex_b1.Thm_GlobalTheory_FinPl_PutIn_tens_apply
import Theorems.hex_a1.hex_d3.Thm_GlobalTheory_LocMod_TensorModel_symplO_half_zero
import Theorems.hex_d8.hex_0a.Thm_P2M_GlobalTheory_LocMod_TensorModel_symplO_add_left__9efbc532c600


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing GlobalTheory.AdForm
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.PutIn GlobalTheory.FinPl.PutIn.HalfOff
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.FinPl.PutIn.HalfOff
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {a b : AE D} (hab : a * b = 0) (hb : b * b = b)
    (Φ Ψ : WO S T → ℂ) {y : WO S T} (hy : IsHalf (cA D a) y) :
    tens b (fun t => ψ (symplO S T t y) * Φ t) Ψ = fun t => ψ (symplO S T t y) * tens b Φ Ψ t := by
  funext t
  have hba : b * a = 0 := by rw [mul_comm, hab]
  have e1 : symplO S T t y = symplO S T (t - b • t) y + symplO S T (b • t) y := by
    rw [← GlobalTheory.LocMod.TensorModel.symplO_add_left', sub_add_cancel]
  rw [tens_apply, tens_apply, e1, GlobalTheory.LocMod.TensorModel.symplO_half_zero hba (half_smul hb t) hy, add_zero, mul_assoc]
end GlobalTheory.FinPl.PutIn.HalfOff
