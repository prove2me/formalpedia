-- Prove2me | solution 1 for CVQKD.Components.productColumnOperator_hasSum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:32.565603+00:00
-- url     : https://prove2.me/submissions/6bbdad93-9c6b-4507-9676-99a8736b0f79

import Definitions.hex_ae.hex_33.Def_CVQKD_Components_FiniteColumnProducts
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Theorems.hex_1e.hex_86.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_count_hasSum

noncomputable section

/-! Finite products of actual one-copy column series. Positive count integrals
provide genuine trace-norm convergence without trace-class completeness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {J : Type*} [Countable J]
open scoped CVQKD.Components.LocalInst_CVQKD_Components_FiniteColumnProducts

theorem solution (n : ℕ) (v : Fin n → J → CanonicalCopy 1)
    (hs : ∀ i, HasSum (fun k => ‖v i k‖ ^ 2) 1) :
    HasSum (fun k => rankOneHermitian (productEveColumn n v k)) (productColumnOperator n v) :=
  densityIntegral_count_hasSum (productEveColumn_integrable n v hs) (fun _ => rankOneHermitian_positive _)
