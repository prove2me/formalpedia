-- Prove2me | solution 1 for UnitaryProducts.norm_sub_smul_one_le_of_eigenvalues
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:23:13.082276+00:00
-- url     : https://prove2.me/submissions/2599a942-ad72-4bd3-90fc-b276e57123d8

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_cb.hex_9b.Thm_UnitaryProducts_proj_univ
public import Theorems.hex_d7.hex_91.Thm_UnitaryProducts_isDiag_eigenvectorBasis
public import Theorems.hex_27.hex_45.Thm_UnitaryProducts_norm_le_of_apply_le
public import Theorems.hex_7c.hex_86.Thm_UnitaryProducts_norm_shift_proj_le


set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {H : 𝕄} (hH : H.IsHermitian) {m w : ℝ}
    (hw0 : 0 ≤ w) (hev : ∀ i, hH.eigenvalues i ∈ Icc m (m + w)) :
    ‖H - (((m + w / 2 : ℝ)) : ℂ) • 1‖ ≤ w / 2 := by
  refine norm_le_of_apply_le (by linarith) fun x ↦ ?_
  rw [map_sub, map_smul, map_one]
  have hbound := norm_shift_proj_le hH.eigenvectorBasis hH.eigenvalues (m := m + w / 2)
    (c := w / 2) (by linarith) (isDiag_eigenvectorBasis hH) (S := Set.univ)
    (fun i _ ↦ abs_le.mpr ⟨by linarith [(hev i).1], by linarith [(hev i).2]⟩) x
  rwa [proj_univ] at hbound
end UnitaryProducts
