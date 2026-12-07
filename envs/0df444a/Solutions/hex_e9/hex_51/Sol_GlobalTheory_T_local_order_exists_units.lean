-- Prove2me | solution 1 for GlobalTheory.T.local_order_exists_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:27:37.875453+00:00
-- url     : https://prove2.me/submissions/91cd9d5f-6150-48ec-936d-0e79fcf07080

import Mathlib
import Definitions.hex_ae.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnits
import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_6c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalOrderExistsUnitsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_3e.Thm_GlobalTheory_UnrTate_exists_unit_ordAt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (v : Pl F) (k : HeightOneSpectrum (𝓞 E) → ℤ), ∃ x : (Fv F v ⊗[F] E)ˣ, ∀ w ∈ Formalism.L2.Host.aboveF (L := E) F v, GlobalTheory.UnrTate.ordAt v w x = k w := by
  first | exact @GlobalTheory.UnrTate.exists_unit_ordAt_eq | exact GlobalTheory.UnrTate.exists_unit_ordAt_eq | (intros; apply GlobalTheory.UnrTate.exists_unit_ordAt_eq <;> assumption)
end _root_.GlobalTheory.T
