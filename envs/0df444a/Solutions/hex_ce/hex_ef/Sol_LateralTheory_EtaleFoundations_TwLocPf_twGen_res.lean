-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TwLocPf.twGen_res
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:42:17.973974+00:00
-- url     : https://prove2.me/submissions/f089cf44-14d7-4c7c-b722-e023ed68b26b

import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
import Theorems.hex_af.hex_7d.Thm_LateralTheory_EtaleFoundations_TwLocPf_ofRings_sec_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwLocPf
namespace LateralTheory.EtaleFoundations.TwLocPf
theorem _root_.solution (q : ℕ) (i : ℤ) (V U : Scheme.{0}) (g : V ⟶ U) (ζ : Prim q Γ(U, ⊤)) :
    Sec.res g (twGen i ζ) = twGen i (ζ.map g.appTop.hom) := by
  refine (ofRings_sec_res (twF q i) g _).trans ?_
  unfold twGen
  congr 1
  change Submodule.Quotient.mk (Finsupp.mapDomain (Prim.map g.appTop.hom) (Finsupp.single ζ 1)) = _
  rw [Finsupp.mapDomain_single]
end LateralTheory.EtaleFoundations.TwLocPf
