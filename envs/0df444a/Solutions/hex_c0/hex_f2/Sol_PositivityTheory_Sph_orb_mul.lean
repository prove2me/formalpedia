-- Prove2me | solution 1 for PositivityTheory.Sph.orb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:08:13.303147+00:00
-- url     : https://prove2.me/submissions/50face7c-ba09-4fbb-bfda-18e9cf56a9c0

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_fe.hex_7b.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunCount
import Theorems.hex_db.hex_e1.Thm_PositivityTheory_Sph_mk_mul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
variable {G : Type} [Group G]
namespace PositivityTheory.Sph
theorem _root_.solution {H : Subgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H) (y : G) : orb H (a * y * b) = orb H y := by
  ext c
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x * a, H.mul_mem hx ha, ?_⟩
    rw [show x * (a * y * b) = x * a * y * b by group]
    exact mk_mul_mem _ hb
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x * a⁻¹, H.mul_mem hx (H.inv_mem ha), ?_⟩
    rw [show x * a⁻¹ * (a * y * b) = x * y * b by group]
    exact (mk_mul_mem _ hb).symm
end PositivityTheory.Sph
