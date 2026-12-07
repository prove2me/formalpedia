-- Prove2me | Theorems.hex_2b.hex_33.Thm_GlobalTheory_ThK_DescB_GenSmooth_exists_proj
-- name    : GlobalTheory.ThK.DescB.GenSmooth.exists_proj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:20:11.94978+00:00
-- url     : https://prove2.me/theorems/2b33d505-9ca4-5c10-ae93-5f831db4487f
-- title:
--   Gen Smooth: exists proj
-- statement:
--   The Gen Smooth construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneConstantTermEquivariant.lean#L64-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsotropicPlaneConstantTermEquivariant.lean#L64-L137

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_96.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsLeSup
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c3.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevSplitOf
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_b7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviIsoPlaneUnique
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_d1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermEquivariant
import Theorems.hex_b3.hex_28.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_proj
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_ColPeriodCompare_exists_proj
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_IsoTorus_exists_proj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_68.hex_83.Thm_GlobalTheory_RealIwasawa_exists_proj
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.DescB.GenSmooth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.DescB.GenSmooth.exists_proj (B : Base F E) {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁}
    (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (Y.J j i) = -Y.J i j) (hP : IsIsoPlane σ B H Y Y₁) :
    ∃ (R : Matrix (Fin n₁) (Fin n) E) (s r : Fin n → E),
      H.ι * R + Matrix.vecMulVec H.x s + Matrix.vecMulVec H.y r = 1 ∧ R * H.ι = 1 ∧
      (H.ι.map σ)ᵀ * Y.J.map σ = Y₁.J.map σ * R := by sorry
