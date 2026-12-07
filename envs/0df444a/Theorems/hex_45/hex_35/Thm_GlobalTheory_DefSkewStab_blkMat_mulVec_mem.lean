-- Prove2me | Theorems.hex_45.hex_35.Thm_GlobalTheory_DefSkewStab_blkMat_mulVec_mem
-- name    : GlobalTheory.DefSkewStab.blkMat_mulVec_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:12:07.489957+00:00
-- url     : https://prove2.me/theorems/45353bb1-0a7e-52d8-b561-4adc31296499
-- title:
--   Def Skew Stab: blk Mat mul Vec mem
-- statement:
--   The Def Skew Stab construction uses the blk Mat mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEmbeddingSkewHermitian.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingEmbeddingSkewHermitian.lean#L120-L126

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_a4.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompactSupersetStab
import Definitions.hex_f3.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosure
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory GlobalTheory.DefSkewStab
open GlobalTheory.DefiniteStab
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DefSkewStab.blkMat_mulVec_mem {n : ℕ} {W : Spc F E n} {W₂ : Spc F E (n + n)} (hL : W₂.L = sumLat finSumFinEquiv W.L W.L)
    {A : Matrix (Fin n) (Fin n) (AE F E)} (hA : ∀ z ∈ latHat W, A *ᵥ z ∈ latHat W) {z : Fin (n + n) → AE F E}
    (hz : z ∈ latHat W₂) : blkMat finSumFinEquiv A 1 *ᵥ z ∈ latHat W₂ := by sorry
