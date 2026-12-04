-- Prove2me | Theorems.hex_01.hex_fd.Thm_GlobalTheory_HeisDeriv_heisD_apply
-- name    : GlobalTheory.HeisDeriv.heisD_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:43:10.95682+00:00
-- url     : https://prove2.me/theorems/01fd38dd-c347-5d39-bea6-d666f9e73afa
-- title:
--   Heis Deriv: heis D apply
-- statement:
--   The Heis Deriv construction uses the heis D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchSchwartzDerivativeHeisenbergLine.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsArchSchwartzDerivativeHeisenbergLine.lean#L69-L73

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f4.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsArchSchwartzDerivativeHeisenbergLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.HeisDeriv
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeisDeriv.heisD_apply {κ : Type} [Fintype κ] (v : κ → mixedEmbedding.mixedSpace F) (y : κ → AF F) (f : SInf F κ)
    (z : κ → mixedEmbedding.mixedSpace F) :
    heisD F v y f z = fderiv ℝ f z v + mult F y z * f z := by sorry
