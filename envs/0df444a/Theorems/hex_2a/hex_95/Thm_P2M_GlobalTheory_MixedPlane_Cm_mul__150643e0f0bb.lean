-- Prove2me | Theorems.hex_2a.hex_95.Thm_P2M_GlobalTheory_MixedPlane_Cm_mul__150643e0f0bb
-- name    : P2M_GlobalTheory_MixedPlane_Cm_mul__150643e0f0bb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:18.059737+00:00
-- url     : https://prove2.me/theorems/2a95d4f3-2552-5c16-b899-4710b63ad9de
-- title:
--   P2 M Global Theory Mixed Plane Cm mul  150643e0f0bb: P2 M Global Theory Mixed Plane Cm mul  150643e0f0bb
-- statement:
--   The P2 M Global Theory Mixed Plane Cm mul  150643e0f0bb construction uses the P2 M Global Theory Mixed Plane Cm mul  150643e0f0bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L136-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneRestrictionPairReal.lean#L136-L141

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
import Definitions.hex_02.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixedPlane
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {x y : Fin n → R}

theorem P2M_GlobalTheory_MixedPlane_Cm_mul__150643e0f0bb (h : R) (h2 : 2 * h = 1) : Cm' h + Cm h + Cm' h * (gram0 : Matrix (Fin 4) (Fin 4) R)ᵀ * Cm h = 0 := by sorry

alias «GlobalTheory».«MixedPlane».«Cm_mul'» := P2M_GlobalTheory_MixedPlane_Cm_mul__150643e0f0bb
