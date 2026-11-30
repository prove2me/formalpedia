-- Prove2me | solution 1 for MassDataLevelSSteps.mul_inv_mem_Nsub_of_same_perp_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:04:39.125482+00:00
-- url     : https://prove2.me/submissions/463c987a-81b8-4769-80f5-273d22279a48

import Mathlib
import Definitions.hex_8c.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_StabilizerPreservesComplement
import Definitions.hex_ff.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_LeviRat
import Theorems.hex_05.hex_7d.Thm_MassDataLevelSSteps_parabolic_unipotent_on_flag
import Theorems.hex_93.hex_e2.Thm_MassDataLevelSSteps_stabilizer_fixes_isotropic_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataLevelSSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
open scoped TensorProduct
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace MassDataLevelSSteps
theorem _root_.solution {r : ℕ} (P : Frame E n r) {s h : HA R σ J} (hs : s ∈ Ssub R σ J P)
    (hh : h ∈ Hsub R σ J P)
    (hsh : ∀ u, InXperp R σ J P u → lin R σ J s u - lin R σ J h u ∈ spanR (F := F) R P.e Set.univ) :
    s * h⁻¹ ∈ Nsub R σ J P := by
  have hh' : h⁻¹ ∈ Hsub R σ J P := inv_mem hh
  refine ⟨fun b => ?_, fun v hv => ?_⟩
  · rw [lin_mul, stabilizer_fixes_isotropic_e P hh' b]
    exact parabolic_unipotent_on_flag P hs b
  · have hu : InXperp R σ J P (lin R σ J h⁻¹ v) := by
      intro a
      rw [← stabilizer_fixes_isotropic_e P hh' a, hR_lin]
      exact hv a
    have := hsh _ hu
    rw [lin_lin_inv] at this
    rw [lin_mul]
    exact this
end MassDataLevelSSteps
