-- Prove2me | solution 1 for P2M_LateralTheory_E_AugBijPf_secLoc__73b0e2899a88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:07:18.024257+00:00
-- url     : https://prove2.me/submissions/31aba10a-b091-464c-bc6c-614a524a1d21

import Definitions.hex_af.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_AugBij
import Definitions.hex_db.hex_79.Def_Development_EtaleCohomology_EtaleSheaves_AugBijPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.AugBijPf
namespace LateralTheory.E.AugBijPf
theorem _root_.solution : SecLoc := by
  intro R _ M T x
  have hmem := Presheaf.imageSieve_mem Scheme.etaleTopology.{0} (toSheafify Scheme.etaleTopology.{0} (Scheme.Γ ⋙ M)) (U := Opposite.op T) x
  obtain ⟨𝒰, h𝒰⟩ := Scheme.exists_cover_of_mem_grothendieckTopology hmem
  have hc := (Scheme.ofArrows_mem_precoverage_iff (P := @Etale)).1 𝒰.mem₀
  refine ⟨𝒰.I₀, 𝒰.X, 𝒰.f, hc.2, fun t => ?_, fun i => ?_⟩
  · obtain ⟨i, v, hv⟩ := hc.1 t; exact ⟨i, v, hv⟩
  · obtain ⟨a, ha⟩ := @h𝒰 _ (𝒰.f i) (by exact Presieve.ofArrows.mk i)
    exact ⟨a, ha.symm⟩
end LateralTheory.E.AugBijPf
