-- Prove2me | Theorems.hex_10.hex_98.Thm_GlobalTheory_PlaneCartan_transport
-- name    : GlobalTheory.PlaneCartan.transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:32:41.471001+00:00
-- url     : https://prove2.me/theorems/1098f72a-f20b-58b9-87c4-260ee22b283d
-- title:
--   Plane Cartan: transport
-- statement:
--   The Plane Cartan construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L40-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L40-L65

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_1d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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

theorem GlobalTheory.PlaneCartan.transport {n : ℕ} {k : Type} [Fintype k] [DecidableEq k] (M : Matrix (Fin n) (Fin n) ℂ)
    (P : Matrix (Fin n) k ℂ) (Q : Matrix k (Fin n) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (G D : Matrix k k ℂ) (hG : Pᵀ * M * P.map star = G) (hD1 : D * D = 1) (hD2 : Dᵀ * G * D.map star = G)
    (hD3 : ∀ y : k → ℂ, y ≠ 0 → 0 < ((D *ᵥ y) ⬝ᵥ G *ᵥ star y).re) : IsCartan M (P * D * Q) := by sorry
