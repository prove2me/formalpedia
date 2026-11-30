-- Prove2me | solution 1 for PI.OmLocU.sc_mul_mem_oEv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:18:34.95805+00:00
-- url     : https://prove2.me/submissions/b6592463-c43b-4169-83c9-23dcf16faa8e

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
namespace PI.OmLocU
theorem _root_.solution {r : Fv F v} (hr : r ∈ v.adicCompletionIntegers F) {o : Fv F v ⊗[F] E}
    (ho : o ∈ OEv (E := E) v) : sc (E := E) v r * o ∈ OEv (E := E) v := by
  unfold OEv at ho ⊢
  have h : sc (E := E) v r * o = (⟨r, hr⟩ : v.adicCompletionIntegers F) • o := by
    first
    | (rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (v.adicCompletionIntegers F) (Fv F v)
        (Fv F v ⊗[F] E)]; rfl)
    | (rw [Algebra.smul_def]; rfl)
    | rfl
  rw [h]
  exact Submodule.smul_mem _ _ ho
end PI.OmLocU
