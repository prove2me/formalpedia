-- Prove2me | Theorems.hex_43.hex_c1.Thm_GlobalTheory_UnipCTLevi_conj_mem
-- name    : GlobalTheory.UnipCTLevi.conj_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:14.825047+00:00
-- url     : https://prove2.me/theorems/43c12a90-bd19-59c7-ab1d-912381bd1c76
-- title:
--   Unip CTLevi: conj mem
-- statement:
--   The Unip CTLevi construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingRationalLevi.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicUnfoldingRationalLevi.lean#L41-L57

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_6d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingRationalLevi
import Theorems.hex_bc.hex_b9.Thm_GlobalTheory_GardingVec_conj_mem
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_HolDict_ModelRep_conj_mem
import Theorems.hex_af.hex_15.Thm_GlobalTheory_RootEx_Model_conj_mem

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCTLevi
open GlobalTheory.UnipCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.UnipCTLevi.conj_mem {n n₁ : ℕ} (Y : Spc F E n) (H : Plane E n n₁) (m : UA σ Y.J)
    (A B : Matrix (Fin n₁) (Fin n₁) (AE F E)) (hAB : B * A = 1)
    (hx : mat m⁻¹ *ᵥ incV F H.x = incV F H.x) (hx' : mat m *ᵥ incV F H.x = incV F H.x)
    (hA : mat m * incM F H.ι = incM F H.ι * A) (hB : mat m⁻¹ * incM F H.ι = incM F H.ι * B)
    (u : UA σ Y.J) (hu : u ∈ unip σ Y H) : m⁻¹ * u * m ∈ unip σ Y H := by sorry
