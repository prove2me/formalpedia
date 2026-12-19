-- Prove2me | solution 1 for CVQKD.Components.componentVector_coeff_finiteProduct
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:36.942485+00:00
-- url     : https://prove2.me/submissions/dec38f73-d7fe-46f2-9843-d2d980406ec7

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Theorems.hex_31.hex_20.Thm_CVQKD_Fock_normalizedCoherent_copy_split

noncomputable section

section
/-! The literal physical coherent vector and actual honest/Eve component
have finite products of their one-copy occupation coefficients. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder TensorProduct
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

private theorem normalizedCoherent_coeff_split (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (d : Occupation (PhysicalModes (n + m))) :
    normalizedCoherent (n + m) Λ d =
      normalizedCoherent n Λ (firstPhysicalOccupation n m d) *
        normalizedCoherent m Λ (secondPhysicalOccupation n m d) := by
  have h := congrArg (fun v : Space (PhysicalModes n ⊕ PhysicalModes m) =>
      v (Finsupp.equivMapDomain (splitModes n m) d))
    (normalizedCoherent_copy_split n m hn hm Λ hΛ)
  change normalizedCoherent (n + m) Λ
      ((Finsupp.equivCongrLeft (splitModes n m)).symm
        ((Finsupp.equivCongrLeft (splitModes n m)) d)) = _ at h
  rw [Equiv.symm_apply_apply] at h
  exact h

private theorem normalizedCoherent_coeff_finiteProduct (r : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (d : Occupation (PhysicalModes (r + 1))) :
    normalizedCoherent (r + 1) Λ d =
      ∏ i : Fin (r + 1), normalizedCoherent 1 Λ (physicalOccupationCopies (r + 1) d i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    conv_rhs => rw [Fin.prod_univ_castSucc]
    rw [normalizedCoherent_coeff_split (r + 1) 1 (by omega) (by omega) Λ hΛ,
      ih]
    simp only [physicalOccupationCopies_first]
    have hs := physicalOccupationCopies_second (r + 1) 1 d 0
    rw [physicalOccupationCopies_one] at hs
    rw [hs]
    rfl
end CVQKD.Components
end

/-! The literal physical coherent vector and actual honest/Eve component
have finite products of their one-copy occupation coefficients. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder TensorProduct
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem solution (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (d e : Occupation (ABModes n)) :
    componentVector n Λ d e = ∏ i : Fin n,
      componentVector 1 Λ (copyOccupationCopies n d i) (copyOccupationCopies n e i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp only [componentVector, physicalEveEquiv_apply]
  rw [normalizedCoherent_coeff_finiteProduct r Λ hΛ]
  simp only [physicalOccupationCopies_paired]
