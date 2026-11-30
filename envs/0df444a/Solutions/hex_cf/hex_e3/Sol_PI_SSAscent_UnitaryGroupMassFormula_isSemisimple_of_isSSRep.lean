-- Prove2me | solution 1 for PI.SSAscent.UnitaryGroupMassFormula.isSemisimple_of_isSSRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:11:12.28373+00:00
-- url     : https://prove2.me/submissions/f43974cd-77df-4b6c-8748-dd2fd2c06369

import Mathlib
import Definitions.hex_8c.hex_80.Def_Formalism_PeriodIntegrals_SSAscent
import Definitions.hex_96.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_TraceNilStep
import Definitions.hex_a3.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SemisimpleTraceForm_IsSemisimpleOfIsSSRep
import Theorems.hex_9d.hex_1f.Thm_PI_SSAscent_UnitaryGroupMassFormula_imAlg_le_stabAlg
import Theorems.hex_b7.hex_61.Thm_PI_SSAscent_UnitaryGroupMassFormula_isInv_restrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
section Bridge
variable {k : Type} [Field k] {a : ℕ}
private theorem mem_liftSub_iff (A : Subalgebra k (Matrix (Fin a) (Fin a) k))
    (W : Submodule k (Fin a → k)) (h : A ≤ stabAlg W) (v : Fin a → k) :
    v ∈ liftSub A W h ↔ v ∈ W :=
  Iff.rfl
private theorem exists_isCompl_of_isSSRep {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin a) k)
    (hρ : PI.SSAscent.IsSSRep ρ) (N : Submodule (imAlg ρ) (Fin a → k)) :
    ∃ N', IsCompl N N' := by
  obtain ⟨W', hW', hc⟩ := hρ (N.restrictScalars k) (isInv_restrict ρ N)
  have hle : imAlg ρ ≤ stabAlg W' := imAlg_le_stabAlg ρ W' hW'
  refine ⟨liftSub (imAlg ρ) W' hle, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro x hxN hxW'
    exact (Submodule.disjoint_def.mp hc.disjoint) x hxN
      ((mem_liftSub_iff _ W' hle x).mp hxW')
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    have hx : x ∈ N.restrictScalars k ⊔ W' := by
      rw [codisjoint_iff.mp hc.codisjoint]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hx
    exact Submodule.mem_sup.mpr ⟨y, hy, z, (mem_liftSub_iff _ W' hle z).mpr hz, hyz⟩
end Bridge
end PI.SSAscent.UnitaryGroupMassFormula
end

set_option autoImplicit false
open PI PI.SSAscent PI.SSAscent.UnitaryGroupMassFormula
open PI.SSAscent
open Matrix
variable {k : Type} [Field k] {a : ℕ}
namespace PI.SSAscent.UnitaryGroupMassFormula
theorem _root_.solution {Γ : Type} [Group Γ] (ρ : Γ →* GL (Fin a) k) (hρ : IsSSRep ρ) :
    IsSemisimpleModule (imAlg ρ) (Fin a → k) := by
  have key : ∀ N : Submodule (imAlg ρ) (Fin a → k), ∃ N', IsCompl N N' :=
    exists_isCompl_of_isSSRep ρ hρ
  haveI : ComplementedLattice (Submodule (imAlg ρ) (Fin a → k)) := ⟨key⟩
  exact ⟨⟩
end PI.SSAscent.UnitaryGroupMassFormula
