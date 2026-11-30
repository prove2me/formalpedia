-- Prove2me | solution 1 for LateralTheory.E.ChartBC_nnmPf.snd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:30:29.297658+00:00
-- url     : https://prove2.me/submissions/7a5be915-eb2b-4a69-ae2f-a5862c81e3d8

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
theorem _root_.solution {A : Type} [CommRing A] {L : Scheme.{0}} (l : L ⟶ Spec (CommRingCat.of A)) (V : L.Opens) :
    (V.ι ≫ l).appTop = l.appLE ⊤ V le_top ≫ L.presheaf.map (homOfLE (Scheme.Opens.ι_image_top V).le).op := by
  unfold Scheme.Hom.appLE
  rw [Category.assoc, ← Functor.map_comp]
  rfl
end LateralTheory.E.ChartBC_nnmPf
