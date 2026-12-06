-- Prove2me | Theorems.hex_12.hex_a9.Thm_GlobalTheory_ThK_PlaneCo_GlueEv_restr_pureA
-- name    : GlobalTheory.ThK.PlaneCo.GlueEv.restr_pureA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:18:06.403402+00:00
-- url     : https://prove2.me/theorems/12a976ab-2768-539b-a737-91ce958df45a
-- title:
--   Glue Ev: restr pure A
-- statement:
--   The Glue Ev construction uses the restr pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityOfReciprocity.lean#L66-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityOfReciprocity.lean#L66-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixExtendByZeroAdd
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroRestrictionNonzeroContinuous
import Definitions.hex_b9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictionAndProduct
import Definitions.hex_82.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityOfReciprocity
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneCo GlobalTheory.ThK.PlaneCo.GlueEv
variable {F : Type} [Field F] [NumberField F] {κ κ' κ₁ : Type} [Fintype κ] [Fintype κ'] [Fintype κ₁]

theorem GlobalTheory.ThK.PlaneCo.GlueEv.restr_pureA (eq : κ ≃ κ' ⊕ κ₁) (f : SInf F κ) (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) :
    restr eq (pureA F f g) = pureA F (GlobalTheory.ThK.AdaptEv.Restr.restrS F eq f) (restr eq g) := by sorry
