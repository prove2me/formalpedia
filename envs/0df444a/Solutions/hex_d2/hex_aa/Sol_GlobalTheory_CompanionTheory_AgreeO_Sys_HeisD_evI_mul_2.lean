-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD.evI_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:32:15.258912+00:00
-- url     : https://prove2.me/submissions/f4c2254b-fa4c-4f0b-ae6f-142e0a69e9aa

import Mathlib
import Definitions.hex_66.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Moderate
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_69.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzHeisLine
import Theorems.hex_f0.hex_7b.Thm_Formalism_L2_Pj_evI_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints GlobalTheory.SquareComm GlobalTheory.CompanionTheory.AgreeO GlobalTheory.CompanionTheory.AgreeO.Sys
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AgreeO GlobalTheory.CompanionTheory.AgreeO.Sys GlobalTheory.CompanionTheory.AgreeO.Sys.HeisD
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (evI realAd At tens Rest IsStd SInf)
open GlobalTheory.WeilM (schr)
open scoped SchwartzMap LineDeriv
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
theorem solution (a b : AF F) : evI F (a * b) = evI F a * evI F b := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
