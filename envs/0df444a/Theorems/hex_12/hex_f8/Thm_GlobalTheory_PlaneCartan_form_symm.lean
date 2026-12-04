-- Prove2me | Theorems.hex_12.hex_f8.Thm_GlobalTheory_PlaneCartan_form_symm
-- name    : GlobalTheory.PlaneCartan.form_symm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:12:54.362167+00:00
-- url     : https://prove2.me/theorems/12f8ed3b-695c-5a9c-9436-befb61018804
-- title:
--   Plane Cartan: form symm
-- statement:
--   The Plane Cartan construction uses the form symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L17-L26

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_1d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
open GlobalTheory GlobalTheory.PlaneCartan
open Matrix

theorem GlobalTheory.PlaneCartan.form_symm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.conjTranspose = M) (x y : Fin n → ℂ) :
    x ⬝ᵥ M *ᵥ star y = star (y ⬝ᵥ M *ᵥ star x) := by sorry
