-- Prove2me | Theorems.hex_2c.hex_ef.Thm_GlobalTheory_ThKTorusLatSum_stepB
-- name    : GlobalTheory.ThKTorusLatSum.stepB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:20:22.459583+00:00
-- url     : https://prove2.me/theorems/2cefcc71-3de3-530e-985f-812f9324ea3f
-- title:
--   Th KTorus Lat Sum: step B
-- statement:
--   The Th KTorus Lat Sum construction uses the step B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSumPolynomialBound.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSumPolynomialBound.lean#L55-L63

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_3e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicThetaSumNormLePolynomialScale
import Definitions.hex_52.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSumPolynomialBound
import Theorems.hex_b5.hex_7b.Thm_Formalism_DivisionValues_stepB
import Theorems.hex_e3.hex_40.Thm_Formalism_L2_Indef_IndefRows_stepB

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorusLatSum
open mixedEmbedding
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThKTorusLatSum.stepB (P P0 : ℝ) (hP0 : 0 < P0) (h : P0 ≤ P) (A N₀ D : ℕ) :
    P ^ A * (1 + P) ^ N₀ * (P ^ (A + N₀ + D))⁻¹ ≤ (1 + P0⁻¹) ^ N₀ * (P0 ^ D)⁻¹ := by sorry
