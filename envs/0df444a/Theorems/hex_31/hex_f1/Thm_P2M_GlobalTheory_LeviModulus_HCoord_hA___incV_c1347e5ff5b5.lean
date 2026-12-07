-- Prove2me | Theorems.hex_31.hex_f1.Thm_P2M_GlobalTheory_LeviModulus_HCoord_hA___incV_c1347e5ff5b5
-- name    : P2M_GlobalTheory_LeviModulus_HCoord_hA___incV_c1347e5ff5b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:44.442697+00:00
-- url     : https://prove2.me/theorems/31f1c869-1a7c-5bd9-bbab-8fe267c575b2
-- title:
--   P2 M Global Theory Levi Modulus HCoord h A   inc V c1347e5ff5b5: P2 M Global Theory Levi Modulus HCoord h A   inc V c1347e5ff5b5
-- statement:
--   The P2 M Global Theory Levi Modulus HCoord h A   inc V c1347e5ff5b5 construction uses the P2 M Global Theory Levi Modulus HCoord h A   inc V c1347e5ff5b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IncMMulVecIncV.lean#L162-L173

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_LeviModulus_HCoord_hA___incV_c1347e5ff5b5 (σ : E →ₐ[F] E) {d d₁ : ℕ} (J : Matrix (Fin d) (Fin d) E) (ι : Matrix (Fin d) (Fin d₁) E)
    (w : Fin d → E) (h : ∀ u, form σ J (ι *ᵥ u) w = 0) (z : Fin d₁ → AE F E) :
    hA σ J (incM F ι *ᵥ z) (incV F w) = 0 := by sorry

alias «GlobalTheory».«LeviModulus».«HCoord».«hA_ι_incV» := P2M_GlobalTheory_LeviModulus_HCoord_hA___incV_c1347e5ff5b5
