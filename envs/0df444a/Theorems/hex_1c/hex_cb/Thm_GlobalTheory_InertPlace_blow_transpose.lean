-- Prove2me | Theorems.hex_1c.hex_cb.Thm_GlobalTheory_InertPlace_blow_transpose
-- name    : GlobalTheory.InertPlace.blow_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:15.905759+00:00
-- url     : https://prove2.me/theorems/1ccb1ef6-383f-5e63-86c1-64e6507ba23f
-- title:
--   Inert Place: blow transpose
-- statement:
--   The Inert Place construction uses the blow transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceUnitaryAdelicHom.lean#L36-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceUnitaryAdelicHom.lean#L36-L41

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_0a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceUnitaryAdelicHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.InertCoord
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertPlace
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)} (hw : Formalism.UG.IsInertAt F E v w) (h : w.under (𝓞 F) = v)

theorem GlobalTheory.InertPlace.blow_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) (w.adicCompletion E)) :
    (blow hw h A)ᵀ = blow hw h Aᵀ := by sorry
