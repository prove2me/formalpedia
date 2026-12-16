-- Prove2me | Theorems.hex_21.hex_cd.Thm_GlobalTheory_AwayFix_Chart_compFin_smul_away
-- name    : GlobalTheory.AwayFix.Chart.compFin_smul_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:53:44.168352+00:00
-- url     : https://prove2.me/theorems/21cd565d-5ad2-5de1-994f-f961b7bdc5d4
-- title:
--   Chart: comp Fin smul away
-- statement:
--   The Chart construction uses the comp Fin smul away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcCompFinAwayPtOfNotMem.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BcCompFinAwayPtOfNotMem.lean#L14-L19

import Mathlib
import Definitions.hex_c2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinAwayIdemOfNotMem
import Definitions.hex_2e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcCompFinAwayPtOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.WeilM GlobalTheory.LocIntw
open GlobalTheory GlobalTheory.LFun GlobalTheory.ThK GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.SWLit GlobalTheory.SWWeil GlobalTheory.SWInt GlobalTheory.LocSW
noncomputable section
open GlobalTheory GlobalTheory.AwayFix GlobalTheory.AwayFix.Chart
open GlobalTheory.AwayFix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.AwayFix.Chart.compFin_smul_away (v : HeightOneSpectrum (𝓞 F)) (a : AF F) (z : AF F ⊗[F] E) :
    compFin F E v (a • z) = evFin F v a • compFin F E v z := by sorry
