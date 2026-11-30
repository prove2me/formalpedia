-- Prove2me | solution 1 for PI.LocMassTypW.column_addition_fixes_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:53:14.04062+00:00
-- url     : https://prove2.me/submissions/551c73fd-2dc0-4cb9-8c56-4c25f7f68e80

import Definitions.hex_a6.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_StepW
import Definitions.hex_fa.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_ColumnAdditionFixesTranspose
import Theorems.hex_ff.hex_14.Thm_P2M_PI_LocMassTypW_kv_inv__747b85f33932
import Theorems.hex_65.hex_ea.Thm_PI_LocMassTypW_congL_smul
import Theorems.hex_d7.hex_83.Thm_PI_LocMassTypW_congL_symm
import Theorems.hex_eb.hex_4c.Thm_PI_LocMassTypW_mem_congruence_subgroup_iff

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
    (ha : a ∈ K1 σ J v Λ g P) : a⁻¹ ∈ K1 σ J v Λ g P := by
  rw [mem_congruence_subgroup_iff] at *
  refine ⟨kv_inv' ha.1, ?_⟩
  have := congL_smul (kv_inv' ha.1) ha.2
  rw [inv_smul_smul] at this
  exact congL_symm this
end PI.LocMassTypW
