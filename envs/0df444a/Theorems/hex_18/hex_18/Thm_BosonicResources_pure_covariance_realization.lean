-- Prove2me | Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
-- name    : BosonicResources.pure_covariance_realization
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-11-27T19:04:40.988195+00:00
-- url     : https://prove2.me/theorems/18187e46-f5bc-4206-a6fd-6ba3a44afe21
-- title:
--   Realization of a pure bosonic Gaussian covariance
-- statement:
--   A positive definite grouped-quadrature covariance W obeying the pure symplectic identity W Ω W = Ω/4 is realized by a centered pure Gaussian Fock state.
-- source:
--   Gaussian pure-state covariance characterization; Chen et al., arXiv:2603.18136, Section 2 and Appendix B.4; Bittel et al., arXiv:2508.14979, adaptive unsqueezing.

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn
open scoped Matrix

namespace BosonicResources
/-- Every positive covariance saturating the symplectic purity identity is realized by
a centered pure Gaussian state. In the vacuum convention W = I/2, the identity is
W Ω W = Ω/4. This is the pure-state case of Gaussian covariance realization, used
to implement the Williamson-transformed readout in the learn-to-unsqueeze protocol. -/
theorem pure_covariance_realization {n : ℕ} (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hW : W.PosDef)
    (hpure : let Ω : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
      W*Ω*W = (1/4:ℝ) • Ω) :
    ∃ ρ : State (Occupation (Fin n)), IsGaussianState ρ 0 W ∧ IsPure ρ := by sorry
end BosonicResources
