-- Prove2me | Theorems.hex_21.hex_f1.Thm_GlobalTheory_MixPer_Decomp_k1t
-- name    : GlobalTheory.MixPer.Decomp.k1t
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T20:49:34.934246+00:00
-- url     : https://prove2.me/theorems/21f1bd5d-af19-5634-afb2-a36139da804f
-- title:
--   Decomp: k1t
-- statement:
--   The Decomp construction uses the k1t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlagUnipotentFourierJacobiGroupStructure.lean#L87-L90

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

theorem GlobalTheory.MixPer.Decomp.k1t (n : GA D S) (u : GL (Fin ρ) (AE D)) (T : Mx D ρ ρ) (hu1 : u.1 = 1 + T)
    (h1 : mt S n ⬝ d.jX = d.jX + d.jX ⬝ T) (B : Mx D ρ S₀.rank) :
    mt S (d.levi u * d.nB ((u⁻¹).1 ⬝ B)) ⬝ d.jX = mt S n ⬝ d.jX := by sorry
