-- Prove2me | solution 1 for LateralTheory.E.ChartBC_nnmPf.restrict_appTop_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:26.128734+00:00
-- url     : https://prove2.me/submissions/da6f3ba9-7866-4a1b-8eba-75c01cb87a3f

import Definitions.hex_60.hex_fa.Def_Development_EtaleCohomology_EtaleSheaves_ProjectiveLineTwoAffineChartsPolynomialGenerated
import Definitions.hex_88.hex_0a.Def_Development_EtaleCohomology_EtaleSheaves_ChartBCNnmPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut LateralTheory.E.GeometricData LateralTheory.E.ProjectiveLineCharts₂
open LateralTheory LateralTheory.E LateralTheory.E.ChartBC_nnmPf
namespace LateralTheory.E.ChartBC_nnmPf
theorem _root_.solution {X Y : Scheme.{0}} (f : X ⟶ Y) (U : Y.Opens) :
    Y.presheaf.map (homOfLE (Scheme.Opens.ι_image_top U).le).op ≫ (f ∣_ U).appTop =
      f.app U ≫ X.presheaf.map (homOfLE (Scheme.Opens.ι_image_top (f ⁻¹ᵁ U)).le).op := by
  rw [morphismRestrict_appTop]
  have e := f.naturality (homOfLE (Scheme.Opens.ι_image_top U).le).op
  calc _ = (Y.presheaf.map (homOfLE (Scheme.Opens.ι_image_top U).le).op ≫ f.app (U.ι ''ᵁ ⊤)) ≫
        X.presheaf.map (eqToHom (image_morphismRestrict_preimage f U ⊤)).op := (Category.assoc _ _ _).symm
    _ = _ := by rw [e, Category.assoc, ← Functor.map_comp]; rfl
end LateralTheory.E.ChartBC_nnmPf
