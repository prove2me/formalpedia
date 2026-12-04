-- Prove2me | Theorems.hex_3d.hex_c4.Thm_GlobalTheory_SDUnique_proj_mem_adm
-- name    : GlobalTheory.SDUnique.proj_mem_adm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:06:21.026592+00:00
-- url     : https://prove2.me/theorems/3dc4270a-a41d-5743-b327-9853a52d8924
-- title:
--   SDUnique: proj mem adm
-- statement:
--   The SDUnique construction uses the proj mem adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasArchDerivativeOnPureTensorUniqueAdelicOperato.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasArchDerivativeOnPureTensorUniqueAdelicOperato.lean#L11-L17

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_68.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchDerivativeOnPureTensorUniqueAdelicOperato
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.VacLn
open GlobalTheory GlobalTheory.SDUnique

theorem GlobalTheory.SDUnique.proj_mem_adm {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] (x₀ : κ → AF F) :
    (LinearMap.proj x₀ : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) ∈ (adeleClass F).adm κ := by sorry
