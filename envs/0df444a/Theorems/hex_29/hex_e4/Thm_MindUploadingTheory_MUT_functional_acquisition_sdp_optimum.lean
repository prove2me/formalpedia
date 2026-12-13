-- Prove2me | Theorems.hex_29.hex_e4.Thm_MindUploadingTheory_MUT_functional_acquisition_sdp_optimum
-- name    : MindUploadingTheory.MUT_functional_acquisition_sdp_optimum
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:42:41.923598+00:00
-- url     : https://prove2.me/theorems/29e4b71e-ca82-549d-949c-bfb895bca9c9
-- title:
--   The functional accuracy-disturbance boundary is an attained physical semidefinite optimum
-- statement:
--   For every nonnegative functional-disturbance budget, the infimum of expected loss over all physical instruments is attained, equals the minimum of the explicit finite Choi semidefinite program, and has a realizing physical instrument. The task constraints compare only the listed observables on each ensemble state, not the full state trace distance.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book, B27 (2026-11-30), https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU/edit?tab=t.gpqqouiykl4 . User-authorized finite-ensemble, finite-decision, functional-observable specification (2026-12-02).

import Definitions.hex_c9.hex_f1.Def_MUT_FunctionalAcquisition
open scoped BigOperators Matrix ComplexOrder

namespace MindUploadingTheory
theorem MUT_functional_acquisition_sdp_optimum {I S R Q : Type}
    [Fintype I] [Fintype S] [Fintype R] [Fintype Q]
    [DecidableEq I] [Nonempty I] [Nonempty S] [Nonempty R] [Nonempty Q]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hn : ∑ s, p s = 1)
    (rho : S → Matrix I I ℂ) (hrho : ∀ s, WildeQIT.IsDensityOperator (rho s))
    (loss : S → R → ℝ) (hloss : ∀ s r, 0 ≤ loss s r)
    (M : Q → Matrix I I ℂ)
    (hM : ∀ q, (M q).PosSemidef ∧ ((1 : Matrix I I ℂ) - M q).PosSemidef)
    (delta : ℝ) (hdelta : 0 ≤ delta) :
    ∃ J : R → Matrix (I × I) (I × I) ℂ,
      MUT_choiFeasible rho M delta J ∧
      MUT_acquisitionValue p rho loss M delta = MUT_choiRisk p rho loss J ∧
      (∀ J', MUT_choiFeasible rho M delta J' →
        MUT_choiRisk p rho loss J ≤ MUT_choiRisk p rho loss J') ∧
      (∃ N : WildeQIT.QChannel I (R × I),
        MUT_recordAdmissible rho M delta N ∧
        MUT_recordRisk p rho loss N = MUT_acquisitionValue p rho loss M delta) := by sorry
end MindUploadingTheory
