-- Prove2me | solution 1 for LateralTheory.E.InjStepPf.dies_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:03:12.19351+00:00
-- url     : https://prove2.me/submissions/2a4b05f0-a316-4537-aa2e-c5a3221a290e

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Theorems.hex_5b.hex_bb.Thm_LateralTheory_E_InjStepPf_resO_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf LateralTheory.E.ZarIndPf
open LateralTheory LateralTheory.E LateralTheory.E.InjStepPf
variable {X S : Scheme.{0}}
namespace LateralTheory.E.InjStepPf
theorem _root_.solution {q : ℕ} {i n : ℤ} (p : X ⟶ S) {V W U : S.Opens} (h1 : V ≤ W) (h2 : W ≤ U)
    (x : Ht q (sch.obj (overO p U)) n i) (hx : pull _ (sch.map (resO p h2)) _ _ x = 0) :
    pull _ (sch.map (resO p (h1.trans h2))) _ _ x = 0 := by
  rw [← resO_comp p h1 h2, Functor.map_comp, pull_comp, hx, map_zero]
end LateralTheory.E.InjStepPf
