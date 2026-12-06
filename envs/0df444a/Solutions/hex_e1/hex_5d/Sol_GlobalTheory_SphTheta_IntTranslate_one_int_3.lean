-- Prove2me | solution 3 for GlobalTheory.SphTheta.IntTranslate.one_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T06:12:37.781024+00:00
-- url     : https://prove2.me/submissions/81b62526-d6a8-4597-b60f-068e713db0b7

import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
import Definitions.hex_29.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitary
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
import Theorems.hex_3e.hex_0c.Thm_P2M_GlobalTheory_ChainOnto_CayleyOrd_intMat_one__f251a3b4d5cc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct
open GlobalTheory GlobalTheory.SphTheta GlobalTheory.SphTheta.IntTranslate
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {m : ℕ}
theorem _root_.solution : (1 : Matrix (Fin m) (Fin m) L) ∈ intMat L (Fin m) (Fin m) := by
  first
  | exact P2M_GlobalTheory_ChainOnto_CayleyOrd_intMat_one__f251a3b4d5cc
  | (intros; exact P2M_GlobalTheory_ChainOnto_CayleyOrd_intMat_one__f251a3b4d5cc)
  | (apply P2M_GlobalTheory_ChainOnto_CayleyOrd_intMat_one__f251a3b4d5cc <;> first | assumption | infer_instance)
