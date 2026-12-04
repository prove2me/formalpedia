-- Prove2me | Theorems.hex_2c.hex_6f.Thm_P2M_GlobalTheory_NormUnitInert_sigmaOf_mul__d8f2d115124a
-- name    : P2M_GlobalTheory_NormUnitInert_sigmaOf_mul__d8f2d115124a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:03:19.37763+00:00
-- url     : https://prove2.me/theorems/2c6fec65-f754-5aa3-b98c-7afc1a329992
-- title:
--   P2 M Global Theory Norm Unit Inert sigma Of mul  d8f2d115124a: P2 M Global Theory Norm Unit Inert sigma Of mul  d8f2d115124a
-- statement:
--   The P2 M Global Theory Norm Unit Inert sigma Of mul  d8f2d115124a construction uses the P2 M Global Theory Norm Unit Inert sigma Of mul  d8f2d115124a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L239-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L239-L240

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.FrobeniusOrbits
open scoped TensorProduct
open GlobalTheory GlobalTheory.NormUnitInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem P2M_GlobalTheory_NormUnitInert_sigmaOf_mul__d8f2d115124a (g h : D.R.GG) : D.host.sigmaOf (g * h) = D.host.sigmaOf g * D.host.sigmaOf h := by sorry

alias «GlobalTheory».«NormUnitInert».«sigmaOf_mul'» := P2M_GlobalTheory_NormUnitInert_sigmaOf_mul__d8f2d115124a
