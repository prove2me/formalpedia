-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_im_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:27:06.966793+00:00
-- url     : https://prove2.me/submissions/faa8acb2-ffe8-403f-858e-467807221803

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab
import Theorems.hex_cb.hex_09.Thm_UpperTheory_V_Z_Sym_Glob_stab_star_int

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ : K}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {x : Lsq K Δ} (h : IsIntegral O x) {c : K} (hc : IsIntegral O (c ^ 2 * Δ)) :
    IsIntegral O (2 * (c * Δ * x.im)) := by
  have hsq : (⟨0, c⟩ : Lsq K Δ) ^ 2 = algebraMap K (Lsq K Δ) (c ^ 2 * Δ) := by
    ext <;> simp [pow_two]
    ring
  have hω : IsIntegral O (⟨0, c⟩ : Lsq K Δ) := by
    refine IsIntegral.of_pow (n := 2) two_pos ?_
    rw [hsq]
    exact hc.map (IsScalarTower.toAlgHom O K (Lsq K Δ))
  have hp := (h.sub (stab_star_int h)).mul hω
  have e : (x - star x) * (⟨0, c⟩ : Lsq K Δ) = algebraMap K (Lsq K Δ) (2 * (c * Δ * x.im)) := by
    ext <;> simp
    ring
  rw [e] at hp
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom O K (Lsq K Δ)) (algebraMap K (Lsq K Δ)).injective).mp hp
end UpperTheory.V.Z.Sym.Glob
