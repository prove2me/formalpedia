-- Prove2me | solution 1 for CVQKD.Operator.ae_mem_matrixBall_truncatedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:15.597268+00:00
-- url     : https://prove2.me/submissions/c569c92c-16bf-4904-ac3d-58c997c54851

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_b2.hex_db.Thm_CVQKD_Operator_measurableSet_truncatedDomain
import Theorems.hex_b0.hex_12.Thm_CVQKD_Operator_truncatedDomain_subset_matrixBall

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

private theorem ae_mem_truncatedDomain (n : ℕ) (η : ℝ) :
    ∀ᵐ A ∂truncatedMeasure n η, A ∈ truncatedDomain η :=
  ae_restrict_mem (measurableSet_truncatedDomain η)
end CVQKD.Operator
end

set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Operator
open CVQKD.Fock CVQKD.Resolution

theorem solution (n : ℕ) {η : ℝ} (hη : η < 1) :
    ∀ᵐ A ∂truncatedMeasure n η, A ∈ matrixBall :=
  (ae_mem_truncatedDomain n η).mono (fun _ hA => truncatedDomain_subset_matrixBall hη hA)
