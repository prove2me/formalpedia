-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.exists_injective_fin
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:35:58.715024+00:00
-- url     : https://prove2.me/submissions/695f5b7e-3530-4aa9-8dba-675f237d32b7

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
theorem solution {α : Type*} : ∀ (n : ℕ) (P : Fin n → α → Prop),
    (∀ i (S : Set α), S.Finite → ∃ a ∉ S, P i a) → ∀ S₀ : Set α, S₀.Finite →
    ∃ f : Fin n → α, Function.Injective f ∧ ∀ i, f i ∉ S₀ ∧ P i (f i)
  | 0, _, _, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, P, h, S₀, hS₀ => by
    obtain ⟨f, hf, hfP⟩ := solution n (fun i => P i.succ) (fun i => h i.succ) S₀ hS₀
    obtain ⟨a, ha, haP⟩ := h 0 (S₀ ∪ Set.range f) (hS₀.union (Set.finite_range f))
    refine ⟨Fin.cons a f, Fin.cons_injective_iff.2 ⟨fun h' => ha (Or.inr h'), hf⟩, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨fun h' => ha (Or.inl h'), haP⟩
    · simpa only [Fin.cons_succ] using hfP j
