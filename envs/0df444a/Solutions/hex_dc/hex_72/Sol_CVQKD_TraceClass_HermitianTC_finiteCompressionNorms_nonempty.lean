-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.finiteCompressionNorms_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:14.955688+00:00
-- url     : https://prove2.me/submissions/4707406d-aa40-4f8e-b581-313bd13a6ee2

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_0d.hex_e4.Thm_CVQKD_TraceClass_HermitianTC_exists_finiteIsometry_containing

noncomputable section

/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (T : HermitianTC H) :
    (finiteCompressionNorms T).Nonempty := by
  obtain ⟨m, J, _⟩ := exists_finiteIsometry_containing (∅ : Finset H)
  exact ⟨_, m, J, rfl⟩
