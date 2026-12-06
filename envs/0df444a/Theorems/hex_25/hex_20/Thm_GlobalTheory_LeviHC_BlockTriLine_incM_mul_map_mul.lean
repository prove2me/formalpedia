-- Prove2me | Theorems.hex_25.hex_20.Thm_GlobalTheory_LeviHC_BlockTriLine_incM_mul_map_mul
-- name    : GlobalTheory.LeviHC.BlockTriLine.incM_mul_map_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:37:25.665024+00:00
-- url     : https://prove2.me/theorems/2520a164-bca6-51e1-81f2-262d4d37f96c
-- title:
--   Block Tri Line: inc M mul map mul
-- statement:
--   The Block Tri Line construction uses the inc M mul map mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L117-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineDerivativeBlockConjugate.lean#L117-L133

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC GlobalTheory.LeviHC.BlockTriLine
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {w : InfinitePlace F}

theorem GlobalTheory.LeviHC.BlockTriLine.incM_mul_map_mul {m : ℕ} (R : Matrix (Fin m) (Fin n) E) (Q : Matrix (Fin n) (Fin m) E)
    (N : Matrix (Fin n) (Fin n) (w.Completion ⊗[F] E)) :
    (incM F R * N.map (placeToAdeles F E w) * incM F Q : Matrix (Fin m) (Fin m) (AE F E)) =
      (R.map (inclR (F := F) w.Completion) * N * Q.map (inclR (F := F) w.Completion)).map (placeToAdeles F E w) := by sorry
