-- Prove2me | solution 1 for GlobalTheory.PdvKm.gdet_pow_dvd_bidet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:14:15.493713+00:00
-- url     : https://prove2.me/submissions/52053675-2a31-41b0-871e-f96ffb044b15

import Mathlib
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_3c.hex_87.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_KerEntHyp
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_0f.hex_07.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_KernelRationalReferenceTuple
import Theorems.hex_3a.hex_6c.Thm_GlobalTheory_PdvKm_gdet_dvd_initMinor
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.PdvKm
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions Formalism.L2.Ker
open MvPolynomial
variable {K : Type} [Field K]
namespace GlobalTheory.PdvKm
theorem _root_.solution {n N : ℕ} (sz : Fin N → ℕ) (hsz : ∀ i, sz i ≤ n) (I : ∀ i, Fin (sz i) → Fin n) (k : ℕ)
    (hk : k ≤ (Finset.univ.filter fun i => sz i = n).card) : gdet K n ^ k ∣ Formalism.GradedWeylDivisibility.bideterminant K sz hsz I := by
  classical
  unfold Formalism.GradedWeylDivisibility.bideterminant
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => sz i = n)]
  refine dvd_mul_of_dvd_left ?_ _
  refine (pow_dvd_pow _ hk).trans ?_
  rw [← Finset.prod_const]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => gdet_dvd_initMinor (I i) (hsz i) (Finset.mem_filter.1 hi).2
end GlobalTheory.PdvKm
