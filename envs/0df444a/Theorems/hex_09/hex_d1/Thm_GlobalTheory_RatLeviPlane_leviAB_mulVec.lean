-- Prove2me | Theorems.hex_09.hex_d1.Thm_GlobalTheory_RatLeviPlane_leviAB_mulVec
-- name    : GlobalTheory.RatLeviPlane.leviAB_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:54:49.694936+00:00
-- url     : https://prove2.me/theorems/09d1c069-3fa4-5d4d-b7a1-00250045bda8
-- title:
--   Rat Levi Plane: levi AB mul Vec
-- statement:
--   The Rat Levi Plane construction uses the levi AB mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulVecMulVecMulVec.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulVecMulVecMulVec.lean#L56-L58

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_28.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulVecMulVecMulVec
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
open GlobalTheory.ConeSmallUnf
noncomputable section
open GlobalTheory GlobalTheory.RatLeviPlane
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.RatLeviPlane.leviAB_mulVec (x y : Fin n → E) (a b : E) (v : Fin n → E) :
    leviAB σ J x y a b *ᵥ v = v + ((a - 1) * form σ J v y) • x + ((b - 1) * form σ J v x) • y := by sorry
