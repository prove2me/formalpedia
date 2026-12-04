-- Prove2me | Theorems.hex_14.hex_b4.Thm_GlobalTheory_AdelicOrthFrame_isLattice_of_commensurable
-- name    : GlobalTheory.AdelicOrthFrame.isLattice_of_commensurable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:59:20.674153+00:00
-- url     : https://prove2.me/theorems/14b4d3a9-0fdb-528b-830b-e798ace4a98b
-- title:
--   Adelic Orth Frame: is Lattice of commensurable
-- statement:
--   The Adelic Orth Frame construction uses the is Lattice of commensurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L199-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralChangeBaseFrameOrthonormal.lean#L199-L222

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

theorem GlobalTheory.AdelicOrthFrame.isLattice_of_commensurable (V : HSpace E) {Λ : Submodule (𝓞 E) (Fin V.rank → E)} {N : ℕ} (hN : 0 < N)
    (h1 : ∀ x : Fin V.rank → E, ∑ i, x i • V.frame i ∈ V.L0 → (N : E) • x ∈ Λ)
    (h2 : ∀ x ∈ Λ, ∑ i, ((N : E) • x) i • V.frame i ∈ V.L0) : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ := by sorry
