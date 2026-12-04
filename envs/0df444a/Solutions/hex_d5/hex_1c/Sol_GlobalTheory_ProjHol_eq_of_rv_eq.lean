-- Prove2me | solution 1 for GlobalTheory.ProjHol.eq_of_rv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:57:11.929921+00:00
-- url     : https://prove2.me/submissions/c469b395-3c0e-48e5-86ac-c6112cd5db73

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyNhdsNEInChart
import Theorems.hex_1f.hex_ac.Thm_GlobalTheory_ProjHol_rv_eq
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ProjHol
variable {N : ℕ}
namespace GlobalTheory.ProjHol
theorem _root_.solution {x y : Sp ℂ ⟶ PSpace ℂ N} (h : x ≫ PSpace.str ℂ N = y ≫ PSpace.str ℂ N) {i : Fin (N + 1)}
    (hx : InChart x i) (hy : InChart y i) (H : ∀ j, rv x i j = rv y i j) : x = y := by
  refine hom_ext h fun p => ⟨⊤, trivial, i, hx, hy, fun j => ?_⟩
  have := H j
  rw [rv_eq hx, rv_eq hy] at this
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1 this
end GlobalTheory.ProjHol
