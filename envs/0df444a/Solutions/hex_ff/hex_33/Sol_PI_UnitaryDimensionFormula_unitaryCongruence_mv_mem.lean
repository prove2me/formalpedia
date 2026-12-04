-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.unitaryCongruence.mv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:54:58.060974+00:00
-- url     : https://prove2.me/submissions/5a0aecb1-876c-47bf-87bd-127b7baae3ce

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
namespace PI.UnitaryDimensionFormula.unitaryCongruence
theorem _root_.solution (M : Matrix (Fin I.n) (Fin I.n) (I.E ⊗[I.F] Af I.F)) (g : ℕ) (S : Set (VA I))
    (N : Submodule (IntAf I.F I.E) (VA I)) (hS : ∀ s ∈ S, M *ᵥ s ∈ N)
    (hm : ∀ y ∈ I.Lf, M *ᵥ ((g : I.E ⊗[I.F] Af I.F) • y) ∈ N) :
    ∀ v ∈ Mo I g S, M *ᵥ v ∈ N := by
  intro v hv
  have h : Submodule.span (IntAf I.F I.E) S ⊔ mL I g ≤ N.comap (mvO I M) := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      intro s hs
      exact hS s hs
    · unfold Formalism.L2.SG.HidaSetting.mL
      rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact hm y hy
  exact h hv
end PI.UnitaryDimensionFormula.unitaryCongruence
