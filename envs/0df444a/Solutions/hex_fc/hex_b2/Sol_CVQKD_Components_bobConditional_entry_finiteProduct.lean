-- Prove2me | solution 1 for CVQKD.Components.bobConditional_entry_finiteProduct
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:59.673652+00:00
-- url     : https://prove2.me/submissions/9b16f66e-19f1-4ef1-9c4e-0bec8105558b

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_da.hex_6f.Def_CVQKD_Components_FiniteCopyCoherent
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_7d.hex_b5.Def_CVQKD_Fock_FiniteOccupationProduct
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_27.hex_fa.Thm_CVQKD_Components_normalizedFiniteCopyBobVector_coeff_product
import Theorems.hex_85.hex_e4.Thm_CVQKD_Components_normalizedFiniteCopyBobVector_eveMarginal
import Theorems.hex_b6.hex_3c.Thm_CVQKD_Components_normalizedOneCopyBobVector_eveMarginal
import Theorems.hex_e0.hex_79.Thm_CVQKD_Components_occupationEntry_hasSum
import Theorems.hex_33.hex_20.Thm_CVQKD_Purification_pureEveMarginal_hasSum

noncomputable section

section
/-! Occupation matrix entries of the literal finite-copy Eve operators.
The identities follow from the actual pure-vector coefficients and full marginal
resolution; no Gaussianity or tensor identity is supplied as a new premise. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem pureEveMarginal_entry_finiteProduct {M N : Type*}
    [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (n : ℕ) (r : Occupation M ≃ (Fin n → Occupation N))
    (ψ : EveSpace (Occupation M) (CanonicalCopy n))
    (φ : Fin n → EveSpace (Occupation N) (CanonicalCopy 1))
    (hc : ∀ d e, ψ d e = ∏ i, φ i (r d i) (copyOccupationCopies n e i))
    (a b : Occupation (ABModes n)) :
    operator (pureEveMarginal ψ) (occupationKet b) a = ∏ i,
      operator (pureEveMarginal (φ i))
        (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  have h := occupationEntry_hasSum (pureEveMarginal_hasSum ψ) a b
  have hi (i : Fin n) := occupationEntry_hasSum (pureEveMarginal_hasSum (φ i))
    (copyOccupationCopies n a i) (copyOccupationCopies n b i)
  have hp := r.hasSum_iff.mpr (finiteProduct_hasSum_complex n _ _ hi)
  apply h.unique
  convert hp using 1
  ext d
  simp only [hc, map_prod, Finset.prod_mul_distrib, Function.comp_def]
end CVQKD.Components
end

/-! Occupation matrix entries of the literal finite-copy Eve operators.
The identities follow from the actual pure-vector coefficients and full marginal
resolution; no Gaussianity or tensor identity is supplied as a new premise. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) (a b : Occupation (ABModes n)) :
    operator (bobConditional n Λ y) (occupationKet b) a = ∏ i : Fin n,
      operator (bobConditional 1 Λ (recordCopy n y i))
        (occupationKet (copyOccupationCopies n b i)) (copyOccupationCopies n a i) := by
  rw [← normalizedFiniteCopyBobVector_eveMarginal n Λ hΛ y]
  simp_rw [← normalizedOneCopyBobVector_eveMarginal Λ hΛ]
  exact pureEveMarginal_entry_finiteProduct n (outcomeOccupationCopies n)
    (normalizedFiniteCopyBobVector n Λ y) (fun i => normalizedOneCopyBobVector Λ (recordCopy n y i))
    (normalizedFiniteCopyBobVector_coeff_product n hn Λ hΛ y) a b
