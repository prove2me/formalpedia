-- Prove2me | Theorems.hex_07.hex_16.Thm_P2M_GlobalTheory_PlaneCartan_star_mulVec__9c35c8474e92
-- name    : P2M_GlobalTheory_PlaneCartan_star_mulVec__9c35c8474e92
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:02:45.301312+00:00
-- url     : https://prove2.me/theorems/07167bf5-5fcb-5f3b-a2f3-39925a32a0e0
-- title:
--   P2 M Global Theory Plane Cartan star mul Vec  9c35c8474e92: P2 M Global Theory Plane Cartan star mul Vec  9c35c8474e92
-- statement:
--   The P2 M Global Theory Plane Cartan star mul Vec  9c35c8474e92 construction uses the P2 M Global Theory Plane Cartan star mul Vec  9c35c8474e92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean#L28-L30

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

theorem P2M_GlobalTheory_PlaneCartan_star_mulVec__9c35c8474e92 {n : ℕ} {k : Type} [Fintype k] (P : Matrix (Fin n) k ℂ) (b : k → ℂ) :
    star (P *ᵥ b) = P.map star *ᵥ star b := by sorry

alias «GlobalTheory».«PlaneCartan».«star_mulVec'» := P2M_GlobalTheory_PlaneCartan_star_mulVec__9c35c8474e92
