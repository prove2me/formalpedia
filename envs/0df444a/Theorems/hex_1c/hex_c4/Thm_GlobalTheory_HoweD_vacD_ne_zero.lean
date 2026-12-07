-- Prove2me | Theorems.hex_1c.hex_c4.Thm_GlobalTheory_HoweD_vacD_ne_zero
-- name    : GlobalTheory.HoweD.vacD_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:16:25.176056+00:00
-- url     : https://prove2.me/theorems/1cc4537b-c108-58a7-8956-060b2a50bb6e
-- title:
--   Howe D: vac D ne zero
-- statement:
--   The Howe D construction uses the vac D ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumLinePlacewiseSignatures.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumLinePlacewiseSignatures.lean#L20-L25

import Mathlib
import Definitions.hex_60.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FramedDConst
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_6f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPairApply
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_80.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchDerivativeOnPureTensorUniqueAdelicOperatoStatement
import Definitions.hex_75.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTracePairingBilinearNondegenerateStatement
import Definitions.hex_e6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzComplexStructureVacuumSolutionEqSmulStatement
import Definitions.hex_25.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumPiTensorHeisenbergFactorwiseSignatureStatement
import Definitions.hex_06.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanPhaseSpaceComplexStructureSignaStatement
import Definitions.hex_c5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumLinePlacewiseSignatures
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.HoweD GlobalTheory.VacLn
open GlobalTheory GlobalTheory.HoweD

theorem GlobalTheory.HoweD.vacD_ne_zero {ι : Type} [Fintype ι] {P Q R S : ι → ℕ} :
    (PiTensorProduct.tprod ℂ fun w : ι => (1 : Pol (P w) (Q w) (R w) (S w))) ≠ 0 := by sorry
