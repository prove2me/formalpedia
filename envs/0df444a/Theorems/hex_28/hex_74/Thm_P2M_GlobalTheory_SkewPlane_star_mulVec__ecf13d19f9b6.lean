-- Prove2me | Theorems.hex_28.hex_74.Thm_P2M_GlobalTheory_SkewPlane_star_mulVec__ecf13d19f9b6
-- name    : P2M_GlobalTheory_SkewPlane_star_mulVec__ecf13d19f9b6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:07.412353+00:00
-- url     : https://prove2.me/theorems/2874c86f-9e10-5bef-ab1a-7829bb266e7c
-- title:
--   P2 M Global Theory Skew Plane star mul Vec  ecf13d19f9b6: P2 M Global Theory Skew Plane star mul Vec  ecf13d19f9b6
-- statement:
--   The P2 M Global Theory Skew Plane star mul Vec  ecf13d19f9b6 construction uses the P2 M Global Theory Skew Plane star mul Vec  ecf13d19f9b6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementCartan.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneComplementCartan.lean#L12-L14

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneComplementCartan
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.SkewPlane

theorem P2M_GlobalTheory_SkewPlane_star_mulVec__ecf13d19f9b6 {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ) (x : Fin k → ℂ) :
    star (A *ᵥ x) = A.map star *ᵥ star x := by sorry

alias «GlobalTheory».«SkewPlane».«star_mulVec'» := P2M_GlobalTheory_SkewPlane_star_mulVec__ecf13d19f9b6
