-- Prove2me | solution 2 for GlobalTheory.PlaceModelOnto.isSBHalf_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:30:40.197803+00:00
-- url     : https://prove2.me/submissions/e4c743ba-79cd-46d9-90cd-e6428ea4a880

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorMemSpanLocalHeisenbergTranslatesStatement
import Definitions.hex_38.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslatesStatement
import Definitions.hex_dd.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceModelOntoLocal
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentity
import Theorems.hex_a7.hex_2a.Thm_GlobalTheory_SymmetricBilinearHalf_sb_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PlaceModelOnto
variable {D : D7}
theorem _root_.solution {m n : ℕ} (a : AE D) (Λ : AddSubgroup (Mx D m n)) : IsSBHalf a Λ 0 := by
  first
  | exact (GlobalTheory.SymmetricBilinearHalf.sb_zero a Λ)
  | (intros; exact (GlobalTheory.SymmetricBilinearHalf.sb_zero a Λ))
  | (apply GlobalTheory.SymmetricBilinearHalf.sb_zero <;> first | assumption | infer_instance)
