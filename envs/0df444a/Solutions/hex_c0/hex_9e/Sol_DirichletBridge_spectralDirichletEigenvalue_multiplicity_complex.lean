-- Prove2me | solution 1 for DirichletBridge.spectralDirichletEigenvalue_multiplicity_complex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:52:20.985717+00:00
-- url     : https://prove2.me/submissions/65f6852c-7bb4-48a5-9983-0402e51015bf

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_dc.hex_07.Thm_DirichletBridge_complexDirichletResolventZero_multiplicity
public import Theorems.hex_73.hex_1c.Thm_DirichletBridge_real_operator_eigenspace_eq_inverse
public import Theorems.hex_0d.hex_90.Thm_DirichletBridge_complex_operator_eigenspace_eq_inverse
public import Theorems.hex_bd.hex_b1.Thm_DirichletBridge_spectralDirichletEigenvalue_multiplicity_real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set
open scoped InnerProductSpace
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω) (lam : ℝ) (hlam : 0 < lam) :
    Set.ncard {j : ℕ | 0 < j ∧ spectralDirichletEigenvalue Ω hbdd j = lam} =
      Module.finrank ℂ
        (PolyaBridge.partialEigenspace (complexDirichletOperator Ω hbdd) (lam : ℂ)) := by
  rw [spectralDirichletEigenvalue_multiplicity_real Ω hopen hne hbdd lam hlam,
    real_operator_eigenspace_eq_inverse Ω hopen hbdd lam hlam.ne',
    complex_operator_eigenspace_eq_inverse Ω hopen hbdd (lam : ℂ)
      (Complex.ofReal_ne_zero.mpr hlam.ne'), ← Complex.ofReal_inv]
  exact (complexDirichletResolventZero_multiplicity Ω hopen hbdd lam⁻¹
    (inv_ne_zero hlam.ne')).symm
end DirichletBridge
