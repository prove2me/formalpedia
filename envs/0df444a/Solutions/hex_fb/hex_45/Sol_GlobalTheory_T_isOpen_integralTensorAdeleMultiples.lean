-- Prove2me | solution 1 for GlobalTheory.T.isOpen_integralTensorAdeleMultiples
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:00.205565+00:00
-- url     : https://prove2.me/submissions/5b46f319-efb0-43fa-aa4e-dc37578305a1

import Mathlib
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiples
import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_67.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiplesStatement
import Theorems.hex_56.hex_0c.Thm_GlobalTheory_HeckeExtend_CE_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ), 0 < N →
    IsOpen (CE F E N : Set (AF F ⊗[F] E)) := by
  first | exact @GlobalTheory.HeckeExtend.CE_isOpen | exact GlobalTheory.HeckeExtend.CE_isOpen | (intros; apply GlobalTheory.HeckeExtend.CE_isOpen <;> assumption)
end _root_.GlobalTheory.T
