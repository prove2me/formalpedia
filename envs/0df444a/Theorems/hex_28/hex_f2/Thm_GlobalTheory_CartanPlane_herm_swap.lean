-- Prove2me | Theorems.hex_28.hex_f2.Thm_GlobalTheory_CartanPlane_herm_swap
-- name    : GlobalTheory.CartanPlane.herm_swap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:02:04.334603+00:00
-- url     : https://prove2.me/theorems/28f28c20-96e9-53c4-aa88-06e5fdfa0025
-- title:
--   Cartan Plane: herm swap
-- statement:
--   The Cartan Plane construction uses the herm swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionExtendSwappingHyperbolicPa.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionExtendSwappingHyperbolicPa.lean#L22-L28

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f9.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionExtendSwappingHyperbolicPa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.CartanPlane
open Matrix

theorem GlobalTheory.CartanPlane.herm_swap {m : Type} [Fintype m] (M : Matrix m m ℂ) (hM : Mᴴ = M) (x y : m → ℂ) :
    y ⬝ᵥ M *ᵥ star x = star (x ⬝ᵥ M *ᵥ star y) := by sorry
