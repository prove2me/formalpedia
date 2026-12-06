-- Prove2me | Theorems.hex_26.hex_96.Thm_GlobalTheory_FockTransv_cplx_eq
-- name    : GlobalTheory.FockTransv.cplx_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:25:17.178235+00:00
-- url     : https://prove2.me/theorems/2696844f-5304-5e45-948d-6c88bf439023
-- title:
--   Fock Transv: cplx eq
-- statement:
--   The Fock Transv construction uses the cplx eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairExistsArchimedeanTranslates.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairExistsArchimedeanTranslates.lean#L33-L38

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_00.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticFormOrthonormalFrames
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFrames
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_44.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairExistsArchimedeanTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FockTransv
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.FockVacuum

theorem GlobalTheory.FockTransv.cplx_eq {ι : Type} {P Q R S : ℕ} (c : ι → Matrix (Ix P Q) (Ix R S) ℂ) (w : ι) :
    cplx ι P Q R S c w = Complex.I • (Jm P Q * c w * (Jm R S)ᵀ) := by sorry
