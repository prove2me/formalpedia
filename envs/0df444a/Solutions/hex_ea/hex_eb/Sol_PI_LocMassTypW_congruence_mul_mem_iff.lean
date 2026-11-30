-- Prove2me | solution 1 for PI.LocMassTypW.congruence_mul_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:02:26.163347+00:00
-- url     : https://prove2.me/submissions/32c972bd-b352-4078-afe7-42f3d90345d6

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Theorems.hex_15.hex_22.Thm_PI_LocMassTypW_congruence_mul_mem
import Theorems.hex_f3.hex_a9.Thm_PI_LocMassTypW_column_addition_fixes_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory NumberField
  IsDedekindDomain
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable {σ J v Λ}
namespace PI.LocMassTypW
theorem _root_.solution {g : ℕ} {r : ℕ} {P : Frame E n r} {a : HA (Fv F v) σ J}
    (ha : a ∈ K1 σ J v Λ g P) (m : HA (Fv F v) σ J) :
    a * m ∈ K1 σ J v Λ g P ↔ m ∈ K1 σ J v Λ g P := by
  refine ⟨fun h => ?_, fun h => congruence_mul_mem ha h⟩
  have := congruence_mul_mem (column_addition_fixes_transpose ha) h
  rwa [← mul_assoc, inv_mul_cancel, one_mul] at this
end PI.LocMassTypW
