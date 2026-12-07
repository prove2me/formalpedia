-- Prove2me | Theorems.hex_0f.hex_0f.Thm_GlobalTheory_PolMatchLin_polMatch_smul_add
-- name    : GlobalTheory.PolMatchLin.polMatch_smul_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T22:36:20.231771+00:00
-- url     : https://prove2.me/theorems/0f0fc4d9-cf65-5aa8-aeb1-378982484fcf
-- title:
--   Pol Match Lin: pol Match smul add
-- statement:
--   The Pol Match Lin construction uses the pol Match smul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolMatchLinearCombination.lean#L72-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolMatchLinearCombination.lean#L72-L131

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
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
open GlobalTheory GlobalTheory.PolMatchLin

theorem GlobalTheory.PolMatchLin.polMatch_smul_add : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
    ∀ Φ Φ' Ψ Ψ' (c : ℂ), PolMatch B G X R Rf Φ Φ' → PolMatch B G X R Rf Ψ Ψ' → PolMatch B G X R Rf (c • Φ + Ψ) (c • Φ' + Ψ') := by sorry
