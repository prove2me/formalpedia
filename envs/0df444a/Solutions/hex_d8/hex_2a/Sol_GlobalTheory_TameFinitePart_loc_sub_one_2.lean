-- Prove2me | solution 2 for GlobalTheory.TameFinitePart.loc_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:09:07.458637+00:00
-- url     : https://prove2.me/submissions/4e8d720b-9dbb-4984-8492-985f481280d9

import Mathlib
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_IntUnit
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_bc.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsInjectiveCharacterOfIsCyclic
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_99.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOne
import Definitions.hex_06.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterPowEqOneFiniteIdelesOfOrderDvd
import Definitions.hex_6a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOne
import Definitions.hex_00.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNthRootIdeleFinitePartOne
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_67.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRoots
import Definitions.hex_41.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitNeOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TameFinitePart
namespace GlobalTheory.TameFinitePart
theorem _root_.solution {E A B : Type} [Field E] [CommRing A] [CommRing B] (i : E →+* A) (f : A →+* B) (e : A) (k : E) (N : ℕ)
    (hN : (N : E) ≠ 0) : f (1 + e * (i k - 1)) - 1 = N • f (e * i ((k - 1) / N)) := by
  rw [← map_nsmul, ← mul_smul_comm, ← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hN, map_add, map_one, map_sub, map_one,
    add_sub_cancel_left]
end GlobalTheory.TameFinitePart
