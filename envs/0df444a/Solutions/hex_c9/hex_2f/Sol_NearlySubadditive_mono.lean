-- Prove2me | solution 1 for NearlySubadditive.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T19:26:59.137663+00:00
-- url     : https://prove2.me/submissions/98e29787-2d2a-48ee-b5c5-c607b35c4d00

module
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import Definitions.hex_49.hex_77.Def_Fekete_Window

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Filter Set
open scoped Topology
open NearlySubadditive
variable {f g : ℕ → ℝ} {μ ν : ℝ} {N M : ℕ} {u v : ℕ → ℝ}
namespace NearlySubadditive
theorem _root_.solution (h : NearlySubadditive f μ N u) (hfg : f ≤ g) (hνμ : ν ≤ μ) (hNM : N ≤ M) :
    NearlySubadditive g ν M u := fun m n hm hmn hn ↦
  (h (hNM.trans hm) hmn (hn.trans (by gcongr))).trans (by linarith [hfg (m + n)])
end NearlySubadditive
