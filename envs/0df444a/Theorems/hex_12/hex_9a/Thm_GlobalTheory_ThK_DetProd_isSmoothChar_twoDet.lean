-- Prove2me | Theorems.hex_12.hex_9a.Thm_GlobalTheory_ThK_DetProd_isSmoothChar_twoDet
-- name    : GlobalTheory.ThK.DetProd.isSmoothChar_twoDet
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:03:35.846553+00:00
-- url     : https://prove2.me/theorems/129ab2cd-295d-55ec-a18e-5b6e30eaf0c9
-- title:
--   Det Prod: is Smooth Char two Det
-- statement:
--   The Det Prod construction uses the is Smooth Char two Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGlLocalComponentExponentLeOne.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericGlLocalComponentExponentLeOne.lean#L17-L19

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_df.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericSubquotientPrincipalSeries
import Definitions.hex_1c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGlLocalComponentExponentLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProd
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.ThK.DetProd.isSmoothChar_twoDet (x x' : ℕ) {χ₁ χ₂ : kˣ →* ℂˣ} (h₁ : IsSmoothChar χ₁) (h₂ : IsSmoothChar χ₂) :
    IsSmoothChar (twoDet x x' χ₁ χ₂) := by sorry
