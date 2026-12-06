-- Prove2me | Theorems.hex_2d.hex_8b.Thm_GlobalTheory_PsiProd_psi_prod
-- name    : GlobalTheory.PsiProd.psi_prod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:37:23.010969+00:00
-- url     : https://prove2.me/theorems/2d8bfc8e-2c23-56a6-8473-2c6401ebb2ec
-- title:
--   Psi Prod: psi prod
-- statement:
--   The Psi Prod construction uses the psi prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAddCharEqArchimedeanMulFinprodLocal.lean#L97-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAddCharEqArchimedeanMulFinprodLocal.lean#L97-L148

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_e1.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalAddCharComponentTrivialIntegersEventually
import Definitions.hex_6d.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAddCharEqArchimedeanMulFinprodLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
open GlobalTheory GlobalTheory.PsiProd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem GlobalTheory.PsiProd.psi_prod : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), Continuous ψ → ∀ x : AF F,
    (Function.mulSupport fun v : Pl F => GlobalTheory.LatVac.psiAt ψ v (evFin F v x)).Finite ∧
    ψ x = ψ (pairA F (fstA F x) 0) * ∏ᶠ v : Pl F, GlobalTheory.LatVac.psiAt ψ v (evFin F v x) := by sorry
