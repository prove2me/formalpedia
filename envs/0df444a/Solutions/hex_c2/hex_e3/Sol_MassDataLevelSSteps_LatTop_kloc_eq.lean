-- Prove2me | solution 1 for MassDataLevelSSteps.LatTop.kloc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:18:22.186054+00:00
-- url     : https://prove2.me/submissions/b74a4bd2-88ca-443a-8f82-f977275eb413

import Mathlib
import Definitions.hex_69.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatTop
import Definitions.hex_66.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LatStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps MassDataLevelSSteps.LatTop
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets Matrix MeasureTheory NumberField IsDedekindDomain
  Topology PI.AdicCompletionValuation
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [FiniteDimensional F E] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace MassDataLevelSSteps.LatTop
theorem _root_.solution (L : Set (Fin n → E)) :
    (Kloc (E := E) v L : Set (GL (Fin n) (Fv F v ⊗[F] E))) =
      {g : GL (Fin n) (Fv F v ⊗[F] E) | ((g : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) ∈
          matStab (latLoc (E := E) v L : Set (Fin n → Fv F v ⊗[F] E)) ∧
        (((g⁻¹ : GL (Fin n) (Fv F v ⊗[F] E)) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E))) ∈
          matStab (latLoc (E := E) v L : Set (Fin n → Fv F v ⊗[F] E))} := by
  ext g
  constructor
  · intro hg
    have hg' : g⁻¹ ∈ Kloc (E := E) v L := (Kloc (E := E) v L).inv_mem hg
    exact ⟨fun x hx => (hg x).1 hx, fun x hx => (hg' x).1 hx⟩
  · rintro ⟨h1, h2⟩
    show ∀ x, _
    intro x
    refine ⟨h1 x, fun hx => ?_⟩
    have h := h2 _ hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.one_mulVec] at h
end MassDataLevelSSteps.LatTop
