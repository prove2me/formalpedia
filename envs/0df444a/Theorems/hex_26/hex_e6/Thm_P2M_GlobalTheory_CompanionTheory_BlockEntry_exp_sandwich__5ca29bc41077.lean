-- Prove2me | Theorems.hex_26.hex_e6.Thm_P2M_GlobalTheory_CompanionTheory_BlockEntry_exp_sandwich__5ca29bc41077
-- name    : P2M_GlobalTheory_CompanionTheory_BlockEntry_exp_sandwich__5ca29bc41077
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:18:58.754939+00:00
-- url     : https://prove2.me/theorems/26e6dee5-b74e-587b-8c2d-af51eaa271f3
-- title:
--   P2 M Global Theory Companion Theory Block Entry exp sandwich  5ca29bc41077: P2 M Global Theory Companion Theory Block Entry exp sandwich  5ca29bc41077
-- statement:
--   The P2 M Global Theory Companion Theory Block Entry exp sandwich  5ca29bc41077 construction uses the P2 M Global Theory Companion Theory Block Entry exp sandwich  5ca29bc41077 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchMatBlockEmbInfGL.lean#L22-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ArchMatBlockEmbInfGL.lean#L22-L48

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_44.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeviBlockCentreFinite_d841507d59ef167d
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_80.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLiAddSmul
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbeddingArchimedeanComponents
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_d8.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DetALeviTorus_8fac101de53ce0a1
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_c8.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ArchMatBlockEmbInfGL
import Theorems.hex_0d.hex_1d.Thm_GlobalTheory_TorFin_IsSkew_exp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockEntry
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem P2M_GlobalTheory_CompanionTheory_BlockEntry_exp_sandwich__5ca29bc41077 {n d : ℕ} (U : Matrix (Fin n) (Fin d) ℂ) (V : Matrix (Fin d) (Fin n) ℂ) (h : V * U = 1)
    (A : Matrix (Fin d) (Fin d) ℂ) : NormedSpace.exp (U * A * V) = 1 + U * (NormedSpace.exp A - 1) * V := by sorry

alias «GlobalTheory».«CompanionTheory».«BlockEntry».«exp_sandwich'» := P2M_GlobalTheory_CompanionTheory_BlockEntry_exp_sandwich__5ca29bc41077
