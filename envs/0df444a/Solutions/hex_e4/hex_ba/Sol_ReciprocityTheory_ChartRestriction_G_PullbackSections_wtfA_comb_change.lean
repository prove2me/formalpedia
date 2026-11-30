-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.wtfA_comb_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:23:40.517356+00:00
-- url     : https://prove2.me/submissions/65182184-45df-4fd0-85ff-55dc24c6e21e

import Definitions.hex_3d.hex_42.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_BcField
import Definitions.hex_9f.hex_1a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameProofs
import Definitions.hex_d7.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_WtFieldPfA
import Theorems.hex_5e.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_pre_prod
import Theorems.hex_50.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_sO_comp
import Theorems.hex_5d.hex_ae.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_wtfA_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l}
variable {S : Type} [CommRing S] (x : Sp S ⟶ Xo.X)
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections
theorem _root_.solution (hA : TanAddSt Xo) {m : ℕ} (V : Fin m → (tEps x ⟶ Xo.univ.t.G))
    (hV : ∀ j, IsTanAt x (V j).left) (M : Matrix (Fin m) (Fin m) S) (a : Fin m → S) :
    wtfA_comb x (fun i => wtfA_comb x V (M i)) a = wtfA_comb x V (Matrix.vecMul a M) := by
  unfold wtfA_comb
  calc ∏ i, wtfA_sO x (a i) ≫ ∏ j, wtfA_sO x (M i j) ≫ V j
      = ∏ i, ∏ j, wtfA_sO x (a i * M i j) ≫ V j := Finset.prod_congr rfl fun i _ => by
        rw [wtfA_pre_prod]
        exact Finset.prod_congr rfl fun j _ => by rw [← Category.assoc, wtfA_sO_comp]
    _ = ∏ j, ∏ i, wtfA_sO x (a i * M i j) ≫ V j := Finset.prod_comm
    _ = ∏ j, wtfA_sO x (Matrix.vecMul a M j) ≫ V j := Finset.prod_congr rfl fun j _ =>
        wtfA_sum x hA (hV j) Finset.univ (fun i => a i * M i j)
end ReciprocityTheory.ChartRestriction.G.PullbackSections
