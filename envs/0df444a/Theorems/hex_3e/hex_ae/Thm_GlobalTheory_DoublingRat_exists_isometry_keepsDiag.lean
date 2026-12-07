-- Prove2me | Theorems.hex_3e.hex_ae.Thm_GlobalTheory_DoublingRat_exists_isometry_keepsDiag
-- name    : GlobalTheory.DoublingRat.exists_isometry_keepsDiag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:29:14.825636+00:00
-- url     : https://prove2.me/theorems/3eaec25e-b738-5fc7-b29b-f5fadaf2e809
-- title:
--   Doubling Rat: exists isometry keeps Diag
-- statement:
--   The Doubling Rat construction uses the exists isometry keeps Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryRationalEmbedding.lean#L24-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnitaryRationalEmbedding.lean#L24-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_3b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryRationalEmbedding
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.DoublingRat

theorem GlobalTheory.DoublingRat.exists_isometry_keepsDiag {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
    (J : Matrix (Fin n) (Fin n) E) (han : ∀ x : Fin n → E, form σ J x x = 0 → x = 0)
    (h : GL (Fin (n + n)) E)
    (hh : h.1ᵀ * dblGram finSumFinEquiv J * h.1.map σ = dblGram finSumFinEquiv J) :
    ∃ D : GL (Fin n) E, D.1ᵀ * J * D.1.map σ = J ∧ KeepsDiag finSumFinEquiv (blkMat finSumFinEquiv 1 D.1 * h.1) := by sorry
