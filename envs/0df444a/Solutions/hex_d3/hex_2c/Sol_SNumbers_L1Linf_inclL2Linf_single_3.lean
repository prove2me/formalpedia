-- Prove2me | solution 3 for SNumbers.L1Linf.inclL2Linf_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:06:12.101485+00:00
-- url     : https://prove2.me/submissions/c23439c6-ded2-415b-93c4-a2aa8d4ecaf3

module
public import Definitions.hex_ea.hex_a1.Def_SNumbers_Gelfand
public import Definitions.hex_c5.hex_c4.Def_SNumbers_Hilbert
public import Definitions.hex_85.hex_69.Def_SNumbers_MaxDifference
public import Definitions.hex_5e.hex_1b.Def_BasicResults_LittleGrothendieck
public import Definitions.hex_87.hex_55.Def_BasicResults_SVD
public import Definitions.hex_d8.hex_d0.Def_AddOns_Approximable
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Sequences
public import Definitions.hex_7a.hex_16.Def_SNumbers_Examples_IdentityL1Linfty
set_option autoImplicit true
@[expose] public section
public section
open scoped ENNReal
open SNumbers SNumbers.L1Linf
variable {𝕜 : Type*} [RCLike 𝕜]
theorem solution (j : ℕ) :
    (inclL2Linf : L2 𝕜 →L[𝕜] Linf 𝕜) (lp.single 2 j (1 : 𝕜)) = lp.single ∞ j (1 : 𝕜) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
