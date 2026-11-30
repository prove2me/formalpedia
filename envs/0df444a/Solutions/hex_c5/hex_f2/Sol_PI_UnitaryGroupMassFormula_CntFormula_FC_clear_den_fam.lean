-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.clear_den_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:46:14.348136+00:00
-- url     : https://prove2.me/submissions/588c5ed5-abfc-4258-adda-0d4d0d184ba2

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Theorems.hex_d6.hex_d8.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_pi_pow_mem
import Theorems.hex_03.hex_d1.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_clear_den
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (o2 : ∀ x : E, ∃ c : 𝒪[F], c ≠ 0 ∧ algebraMap F E c * x ∈ M.L.O)
    (o3 : ∀ x ∈ M.L.O, x ≠ 0 → ∃ j : ℕ, ∃ u ∈ M.L.O, (∃ w ∈ M.L.O, u * w = 1) ∧
      x = algebraMap F E ϖ ^ j * u) {ι : Type} [Fintype ι] (g : ι → E) :
    ∃ N : ℕ, ∀ a, algebraMap F E (ϖ : F) ^ N * g a ∈ M.L.O := by
  choose j hj using fun a => clear_den o2 o3 (g a)
  refine ⟨∑ a, j a, fun a => ?_⟩
  have hle : j a ≤ ∑ a, j a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact M.L.O.mul_mem (pi_pow_mem _) (hj a)
end PI.UnitaryGroupMassFormula.CntFormula.FC
