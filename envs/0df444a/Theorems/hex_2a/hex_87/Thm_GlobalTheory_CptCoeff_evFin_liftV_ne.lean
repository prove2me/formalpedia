-- Prove2me | Theorems.hex_2a.hex_87.Thm_GlobalTheory_CptCoeff_evFin_liftV_ne
-- name    : GlobalTheory.CptCoeff.evFin_liftV_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:30:19.883767+00:00
-- url     : https://prove2.me/theorems/2a87b463-bff7-5954-8885-905ae86d386f
-- title:
--   Cpt Coeff: ev Fin lift V ne
-- statement:
--   The Cpt Coeff construction uses the ev Fin lift V ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelArchimedeanUnipotentSupport.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaKernelArchimedeanUnipotentSupport.lean#L75-L76

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_81.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2Statement
import Definitions.hex_9f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelArchimedeanUnipotentSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.CptCoeff
open MeasureTheory Matrix ComplexConjugate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CptCoeff.evFin_liftV_ne {v w : Pl F} (h : w ≠ v) (a : Fv F v) : evFin F w (GlobalTheory.LatVac.liftV v a) = 0 := by sorry
