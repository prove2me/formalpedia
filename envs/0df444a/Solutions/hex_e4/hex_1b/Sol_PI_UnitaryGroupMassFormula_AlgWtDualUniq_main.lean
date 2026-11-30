-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.AlgWtDualUniq.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:31:37.162302+00:00
-- url     : https://prove2.me/submissions/364997db-2dbd-4277-bd1d-096184156c4d

import Definitions.hex_d2.hex_a5.Def_Formalism_LocalToGlobal_AdelicCompactOpens_UniROfUniRT
import Definitions.hex_4c.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualUniqueness_SelfInjective
import Definitions.hex_f6.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightDualUniqueness_Imports
import Theorems.hex_3c.hex_29.Thm_PI_UnitaryGroupMassFormula_AlgWtDualUniq_dual_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.Aut Formalism.L2.NG
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.AlgWtDualUniq
namespace PI.UnitaryGroupMassFormula.AlgWtDualUniq
theorem _root_.solution (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) : Formalism.L2.Props.DualUnique L n := by

  have fd : ∀ c : AlgWt L n, FiniteDimensional ℂ c.W := by
    intro c
    have h := c.alg
    unfold Formalism.AUTREP.IsAlgWeight at h
    exact h.1
  intro a b b' h1 h2
  obtain ⟨B, hB0, hB⟩ := h1
  obtain ⟨C, hC0, hC⟩ := h2
  haveI := fd a
  haveI := fd b
  haveI := fd b'
  haveI : a.ρ.IsIrreducible := a.irr
  haveI : b.ρ.IsIrreducible := b.irr
  haveI : b'.ρ.IsIrreducible := b'.irr
  exact dual_unique B hB hB0 C hC hC0
end PI.UnitaryGroupMassFormula.AlgWtDualUniq
