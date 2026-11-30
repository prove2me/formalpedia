-- Prove2me | solution 1 for GlobalTheory.Published.SemiAbelianHomExtension.Edge.concl_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:19:16.812801+00:00
-- url     : https://prove2.me/submissions/03418b8e-d014-47aa-82cb-81bb000e1486

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
import Theorems.hex_62.hex_3a.Thm_GlobalTheory_Published_SemiAbelianHomExtension_Edge_concl_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.SemiAbelianHomExtension GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique
namespace GlobalTheory.Published.SemiAbelianHomExtension.Edge
theorem _root_.solution (K : Type) [Field K] (U : (Sp K).Opens) (hU : Dense (U : Set (Sp K)))
    (G H : Over (Sp K)) [GrpObj G] [GrpObj H] (hG : IsSemiAbelian G) (hH : IsSemiAbelian H) : Concl U G H := by
  obtain rfl : U = ⊤ := by
    obtain ⟨y, hy⟩ := hU.nonempty
    have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    ext x
    exact ⟨fun _ => trivial, fun _ => Subsingleton.elim y x ▸ hy⟩
  exact concl_top (GlobalTheory.IsNormalScheme.pred _) G H hG hH
end GlobalTheory.Published.SemiAbelianHomExtension.Edge
