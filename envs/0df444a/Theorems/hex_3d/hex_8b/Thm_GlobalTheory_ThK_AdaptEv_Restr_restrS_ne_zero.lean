-- Prove2me | Theorems.hex_3d.hex_8b.Thm_GlobalTheory_ThK_AdaptEv_Restr_restrS_ne_zero
-- name    : GlobalTheory.ThK.AdaptEv.Restr.restrS_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:17:16.395071+00:00
-- url     : https://prove2.me/theorems/3d8b9e1c-ef0a-5792-bb2b-b9ba985a0250
-- title:
--   Restr: restr S ne zero
-- statement:
--   The Restr construction uses the restr S ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendByZeroRestrictionNonzeroContinuous.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtendByZeroRestrictionNonzeroContinuous.lean#L50-L61

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuous
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.AdaptEv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.AdaptEv GlobalTheory.ThK.AdaptEv.Restr
open scoped Classical
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.ThK.AdaptEv.Restr.restrS_ne_zero {κ ι κ₁ : Type} [Fintype κ] [Fintype κ₁] (eq : κ ≃ ι ⊕ κ₁) : restrS F eq ≠ 0 := by sorry
