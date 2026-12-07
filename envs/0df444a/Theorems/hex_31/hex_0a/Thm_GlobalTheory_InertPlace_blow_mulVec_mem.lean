-- Prove2me | Theorems.hex_31.hex_0a.Thm_GlobalTheory_InertPlace_blow_mulVec_mem
-- name    : GlobalTheory.InertPlace.blow_mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:11:43.001505+00:00
-- url     : https://prove2.me/theorems/310a77c7-7e2a-5959-b468-99e7d8e63c88
-- title:
--   Inert Place: blow mul Vec mem
-- statement:
--   The Inert Place construction uses the blow mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceUnitaryAdelicHom.lean#L145-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInertPlaceUnitaryAdelicHom.lean#L145-L172

import Mathlib
import Definitions.hex_81.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InclRMulPtAt
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_0a.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertPlaceUnitaryAdelicHom
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.InertPlace.blow_mulVec_mem {n : ℕ} (X : Spc F E n) (A : Matrix (Fin n) (Fin n) (w.adicCompletion E))
    (hA : ∀ x ∈ GlobalTheory.LFun.latAt w X.L, A *ᵥ x ∈ GlobalTheory.LFun.latAt w X.L) :
    ∀ z ∈ GlobalTheory.InertSph.latAt X v, blow hw h A *ᵥ z ∈ GlobalTheory.InertSph.latAt X v := by sorry
