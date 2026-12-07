-- Prove2me | Theorems.hex_0b.hex_bf.Thm_GlobalTheory_MixPer_Decomp_unique_levi
-- name    : GlobalTheory.MixPer.Decomp.unique_levi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T20:49:39.58937+00:00
-- url     : https://prove2.me/theorems/0bbf8394-815b-5afa-8b1d-284fede08960
-- title:
--   Decomp: unique levi
-- statement:
--   The Decomp construction uses the unique levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L224-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L224-L239

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Decomp
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)

theorem GlobalTheory.MixPer.Decomp.unique_levi {u u' : GL (Fin ρ) (AE D)} {b b' : Mx D ρ S₀.rank} {c c' : skewA D ρ}
    (e : d.levi u * (d.nB b * d.nC c) = d.levi u' * (d.nB b' * d.nC c')) : u = u' ∧ b = b' ∧ c = c' := by sorry
