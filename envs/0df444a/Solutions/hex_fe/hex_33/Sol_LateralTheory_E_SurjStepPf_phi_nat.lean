-- Prove2me | solution 1 for LateralTheory.E.SurjStepPf.phi_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:59:27.233471+00:00
-- url     : https://prove2.me/submissions/bf47cd00-1bae-4601-9557-f28faf15be89

import Definitions.hex_9a.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_ZarIndPf
import Definitions.hex_cc.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_SurjStepPf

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
open LateralTheory LateralTheory.E LateralTheory.E.SurjStepPf
set_option linter.unusedSimpArgs false
variable {X S : Scheme.{0}}
namespace LateralTheory.E.SurjStepPf
theorem _root_.solution {Y : Scheme.{0}} (f : Y ⟶ X) (p : X ⟶ S) (V W : S.Opens) :
    pullback.map _ _ _ _ (fO f p V) (fO f p W) (fO f p (V ⊔ W)) (fO_res f p le_sup_left) (fO_res f p le_sup_right) ≫ phi p V W =
      phi (f ≫ p) V W ≫ fO f p (V ⊓ W) := by
  rw [← cancel_mono (resO p (inf_le_left.trans le_sup_left : V ⊓ W ≤ V ⊔ W)), Category.assoc, Category.assoc, phi_fac,
    ← fO_res, phi_fac_assoc, fO_res, ← Category.assoc, ← Category.assoc]
  congr 1
  exact pullback.lift_fst _ _ _
end LateralTheory.E.SurjStepPf
