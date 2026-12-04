-- Prove2me | Theorems.hex_1a.hex_d1.Thm_GlobalTheory_PlaneCartan_entry_eq
-- name    : GlobalTheory.PlaneCartan.entry_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:33:04.549482+00:00
-- url     : https://prove2.me/theorems/1ad13e02-ddae-5158-bc5c-d24b9b04563d
-- title:
--   Plane Cartan: entry eq
-- statement:
--   The Plane Cartan construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L11-L15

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

theorem GlobalTheory.PlaneCartan.entry_eq {n : ℕ} {k l : Type} [Fintype k] [Fintype l] (A : Matrix (Fin n) k ℂ) (M : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) l ℂ) (j : k) (m : l) :
    (Aᵀ * M * B) j m = (fun i => A i j) ⬝ᵥ M *ᵥ (fun i => B i m) := by sorry
