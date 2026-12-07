-- Prove2me | Theorems.hex_10.hex_6c.Thm_GlobalTheory_LeviQuot_unitary
-- name    : GlobalTheory.LeviQuot.unitary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:10:14.474536+00:00
-- url     : https://prove2.me/theorems/106c61fc-7bf9-5f98-8f58-3b5d376f6d9a
-- title:
--   Levi Quot: unitary
-- statement:
--   The Levi Quot construction uses the unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleStabilizer.lean#L202-L255
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleStabilizer.lean#L202-L255

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_Published_JacquetShalikaRigidity_unitary
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
open GlobalTheory GlobalTheory.LeviQuot
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n b : ℕ}
variable {J : Matrix (Fin n) (Fin n) E} {ι : Matrix (Fin n) (Fin b) E} {J₁ : Matrix (Fin b) (Fin b) E}
  {x y : Fin n → E} {K : Matrix (Fin n) (Fin n) (AE F E)} {l : (AE F E)ˣ}

theorem GlobalTheory.LeviQuot.unitary (S : Matrix (Fin b) (Fin n) E)
    (hP : ι * S + vecMulVec x (cvec σ J y) + vecMulVec y (cvec σ J x) = 1)
    (hcx : cvec σ J x ᵥ* ι = 0) (hxJ : x ᵥ* (J * ι.map σ) = 0) (hxcx : x ⬝ᵥ cvec σ J x = 0)
    (gram : ιᵀ * J * ι.map σ = J₁) (hU : Kᵀ * incM F J * K.map (cA σ) = incM F J)
    (hK : K *ᵥ incV F x = (l : AE F E) • incV F x) :
    (incM F S * K * incM F ι)ᵀ * incM F J₁ * (incM F S * K * incM F ι).map (cA σ) = incM F J₁ := by sorry
