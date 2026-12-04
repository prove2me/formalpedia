-- Prove2me | Theorems.hex_09.hex_1b.Thm_GlobalTheory_AdelicOrthFrame_exists_orth_space
-- name    : GlobalTheory.AdelicOrthFrame.exists_orth_space
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:21.419047+00:00
-- url     : https://prove2.me/theorems/091b2aba-53ad-501b-a0a9-ae048dfd7c33
-- title:
--   Adelic Orth Frame: exists orth space
-- statement:
--   The Adelic Orth Frame construction uses the exists orth space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L254-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L254-L263

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E
variable {n : ℕ}

theorem GlobalTheory.AdelicOrthFrame.exists_orth_space (hc : CMData 𝔽 E) (V : HSpace E) {β : GL (Fin V.rank) 𝔸}
    {Λ : Submodule (𝓞 E) (Fin V.rank → E)} {N : ℕ} (hβ : Formalism.L2.DIV.IsFrame β Λ)
    (h : Formalism.L2.Herm.dualL hc V Λ = Λ) (hN : 0 < N)
    (h1 : ∀ x : Fin V.rank → E, ∑ i, x i • V.frame i ∈ V.L0 → (N : E) • x ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∑ i, ((N : E) • x) i • V.frame i ∈ V.L0) :
    ∃ u : GL (Fin V.rank) 𝕆, Formalism.UG.cT (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af 𝔽))
      (β * Formalism.L2.DIV.intGL 𝔽 E V.rank u).val * V.gram.map (Formalism.UG.inclE (F := 𝔽) (Formalism.L2.Herm.Af 𝔽)) *
      (β * Formalism.L2.DIV.intGL 𝔽 E V.rank u).val = 1 := by sorry
