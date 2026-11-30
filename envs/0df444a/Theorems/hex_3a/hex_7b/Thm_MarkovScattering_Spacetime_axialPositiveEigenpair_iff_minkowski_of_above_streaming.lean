-- Prove2me | Theorems.hex_3a.hex_7b.Thm_MarkovScattering_Spacetime_axialPositiveEigenpair_iff_minkowski_of_above_streaming
-- name    : MarkovScattering.Spacetime.axialPositiveEigenpair_iff_minkowski_of_above_streaming
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:40:54.120657+00:00
-- url     : https://prove2.me/theorems/3a7be188-2224-5e9d-908d-05754c8d05dd
-- title:
--   Positive two-phase axial eigenpairs above streaming lie exactly on the shell
-- statement:
--   For the model with uniform axial redraw and equal positive phase rates γ, suppose E>|q|. There is an eigenpair with both phase functions positive on [−1,1] and eigenvalue E−γ precisely when E²−q²=γ².
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/SpacetimeVelocityJump.lean#L105-L154

import Definitions.hex_34.hex_e7.Def_MarkovScattering_AxialVelocityJumpShell

set_option autoImplicit false
open Set MeasureTheory MarkovScattering.Spacetime
noncomputable section

theorem MarkovScattering.Spacetime.axialPositiveEigenpair_iff_minkowski_of_above_streaming {γ q E : ℝ} (hγ : 0 < γ)
    (hE : |q| < E) :
    (∃ f : AxialObservable, IsPositiveAxialEigenpair γ q E f) ↔
      E ^ 2 - q ^ 2 = γ ^ 2 := by sorry
