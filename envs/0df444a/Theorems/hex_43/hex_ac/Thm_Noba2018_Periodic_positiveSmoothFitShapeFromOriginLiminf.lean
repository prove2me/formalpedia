-- Prove2me | Theorems.hex_43.hex_ac.Thm_Noba2018_Periodic_positiveSmoothFitShapeFromOriginLiminf
-- name    : Noba2018.Periodic.positiveSmoothFitShapeFromOriginLiminf
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:00:41.451522+00:00
-- url     : https://prove2.me/theorems/43ac93c8-e7ad-51b0-9943-3bd4c3b891c0
-- title:
--   Origin threshold detects a positive smooth-fit crossing
-- statement:
--   Under the one-crossing smooth-fit shape, positivity somewhere is equivalent to the corresponding strict threshold for the extended right-hand origin slope.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.positiveSmoothFitShapeFromOriginLiminf (D K ρ h : ℝ → ℝ) (d s : ℝ) (hs : 0 < s)
    (hK : Tendsto K (𝓝[>] (0:ℝ)) (𝓝 d))
    (hρ : Tendsto ρ (𝓝[>] (0:ℝ)) (𝓝 s))
    (hρpos : ∀ t > 0, 0 < ρ t)
    (hrel : ∀ t > 0, D t = K t + ρ t * h t)
    (hleft : ∀ x > 0, 0 < h x → ∀ y ∈ Ioo 0 x, h x ≤ h y) :
    (d : EReal) < Filter.liminf (fun t => (D t : EReal)) (𝓝[>] (0:ℝ)) ↔
      ∃ x > 0, 0 < h x := by sorry
