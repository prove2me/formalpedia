-- Prove2me | solution 1 for LateralTheory.E.LocACPf.surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:12:24.470603+00:00
-- url     : https://prove2.me/submissions/86c764a4-0b77-4435-8647-e28b3fdb3578

import Definitions.hex_ec.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_CompCut
import Definitions.hex_1c.hex_94.Def_Development_EtaleCohomology_EtaleSheaves_LocACPf
import Theorems.hex_0b.hex_36.Thm_LateralTheory_E_LocACPf_map_idem_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.BuildCut LateralTheory.E.CompCut
open LateralTheory LateralTheory.E LateralTheory.E.LocACPf
variable {W : Type} [CommRing W]
namespace LateralTheory.E.LocACPf
theorem _root_.solution (hW : ProdACF W) (p : Ideal W) [p.IsPrime] :
    Function.Surjective (algebraMap W (Localization.AtPrime p)) := by
  intro x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
  obtain ⟨e, u, he, hu, hs⟩ := hW.2 (s : W)
  have hne : e ∉ p := fun h => s.2 (hs ▸ p.mul_mem_right u h)
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨a * e * v, ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, hs]
  have : a * e * v * (e * u) = a * e * e * (v * u) := by ring
  rw [this, hv, mul_one, mul_assoc, he.eq, map_mul, map_idem_one hW p he hne, mul_one]
end LateralTheory.E.LocACPf
