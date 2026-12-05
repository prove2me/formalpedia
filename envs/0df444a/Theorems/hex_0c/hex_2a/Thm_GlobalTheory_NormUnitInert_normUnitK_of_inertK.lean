-- Prove2me | Theorems.hex_0c.hex_2a.Thm_GlobalTheory_NormUnitInert_normUnitK_of_inertK
-- name    : GlobalTheory.NormUnitInert.normUnitK_of_inertK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:20:37.442484+00:00
-- url     : https://prove2.me/theorems/0c2a70a7-7c48-5956-a97f-d8d8eae17f80
-- title:
--   Norm Unit Inert: norm Unit K of inert K
-- statement:
--   The Norm Unit Inert construction uses the norm Unit K of inert K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L518-L520
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormProdCmEmbeddingsEqOneOfInert.lean#L518-L520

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
open scoped Pointwise
variable {D : D7}

theorem GlobalTheory.NormUnitInert.normUnitK_of_inertK {p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p]) (hp2 : p ≠ 2)
    (hI : Formalism.MainNotions.GL3Theta.InertK D p) : NormUnitK D p lam := by sorry
