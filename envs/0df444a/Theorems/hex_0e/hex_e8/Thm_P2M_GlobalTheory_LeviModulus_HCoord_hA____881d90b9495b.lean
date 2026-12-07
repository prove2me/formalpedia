-- Prove2me | Theorems.hex_0e.hex_e8.Thm_P2M_GlobalTheory_LeviModulus_HCoord_hA____881d90b9495b
-- name    : P2M_GlobalTheory_LeviModulus_HCoord_hA____881d90b9495b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:10:52.571176+00:00
-- url     : https://prove2.me/theorems/0ee8473d-1a94-52f6-b6ab-4fb1a1158f8e
-- title:
--   P2 M Global Theory Levi Modulus HCoord h A    881d90b9495b: P2 M Global Theory Levi Modulus HCoord h A    881d90b9495b
-- statement:
--   The P2 M Global Theory Levi Modulus HCoord h A    881d90b9495b construction uses the P2 M Global Theory Levi Modulus HCoord h A    881d90b9495b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHomeomorphHeisenberg.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHomeomorphHeisenberg.lean#L48-L56

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenberg
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass GlobalTheory.LeviModulus.HCoord
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviModulus_HCoord_hA____881d90b9495b (σ : E →ₐ[F] E) {n n₁ : ℕ} (J : Matrix (Fin n) (Fin n) E) (J₁ : Matrix (Fin n₁) (Fin n₁) E)
    (ι : Matrix (Fin n) (Fin n₁) E) (hg : ιᵀ * J * ι.map σ = J₁) (a w : Fin n₁ → AE F E) :
    hA σ J (incM F ι *ᵥ a) (incM F ι *ᵥ w) = hA σ J₁ a w := by sorry

alias «GlobalTheory».«LeviModulus».«HCoord».«hA_ιι» := P2M_GlobalTheory_LeviModulus_HCoord_hA____881d90b9495b
