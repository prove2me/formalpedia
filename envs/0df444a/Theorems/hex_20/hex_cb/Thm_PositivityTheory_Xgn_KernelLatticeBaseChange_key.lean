-- Prove2me | Theorems.hex_20.hex_cb.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_key
-- name    : PositivityTheory.Xgn.KernelLatticeBaseChange.key
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:49:40.979677+00:00
-- url     : https://prove2.me/theorems/20cb3c65-1a5a-5232-8903-e84db16db66b
-- title:
--   Kernel Lattice Base Change: key
-- statement:
--   The Kernel Lattice Base Change construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L76-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/KernelLatticeBaseChange.lean#L76-L109

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
variable {Ω C : Type} [Field Ω] [Field C] [Algebra Ω C]

theorem PositivityTheory.Xgn.KernelLatticeBaseChange.key {o : Type} [CommRing o] [Algebra o C] (RC : Subalgebra o C) {ι κ : Type} [Fintype ι]
    (Δ : AddSubgroup ((ι → Ω) × (κ → Ω))) (M : AddSubgroup (ι → Ω)) (U : Submodule Ω (ι → Ω))
    (hU : Summand M U) (σ : (ι → Ω) →ₗ[Ω] (κ → Ω)) (hσ : ∀ v ∈ M, v ∈ U → (v, σ v) ∈ Δ)
    (hσ' : ∀ x ∈ Δ, x.1 ∈ M ∧ (x.1, σ x.1) ∈ Δ) {x : (ι → C) × (κ → C)}
    (hx : x ∈ spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' Δ))
    (hxU : x.1 ∈ Submodule.span C (bcMap Ω C ι '' U)) :
    x ∈ spanOver RC (Prod.map (bcMap Ω C ι) (bcMap Ω C κ) '' {y | y ∈ Δ ∧ y.1 ∈ U}) := by sorry
