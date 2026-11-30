-- Prove2me | Theorems.hex_30.hex_a0.Thm_GlobalTheory_RealPar_CoverURep_inducing_pair
-- name    : GlobalTheory.RealPar.CoverURep.inducing_pair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:31:29.733074+00:00
-- url     : https://prove2.me/theorems/30a0f492-56f6-554a-9fdf-0de5243b5219
-- title:
--   Cover URep: inducing pair
-- statement:
--   The Cover URep construction uses the inducing pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/DiscreteSeriesCoverIrreducibleUnitary.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/DiscreteSeriesCoverIrreducibleUnitary.lean#L24-L33

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_fa.hex_a2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactExponentialSurjective
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_IsotypicSignedParameters
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsBlockOrd
import Definitions.hex_42.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DiscreteSeriesCoverIrreducibleUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.RealPar Matrix MeasureTheory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RealPar GlobalTheory.RealPar.CoverURep
variable {p q n : ℕ}

theorem GlobalTheory.RealPar.CoverURep.inducing_pair (T : GrpData p q) (e : Ix p q ≃ Fin n) :
    Topology.IsInducing (fun x : T.G =>
      (Matrix.reindex e e ((T.cov x : GL (Ix p q) ℂ) : Mat p q), ((T.sq x : ℂˣ) : ℂ))) := by sorry
