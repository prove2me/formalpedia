-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.tr_mg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:21.054963+00:00
-- url     : https://prove2.me/submissions/c42c618f-d312-4092-a06d-a5685bb53829

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_c5.hex_db.Thm_GlobalTheory_ZH_TwSec_gm_stalkMap
import Theorems.hex_4f.hex_39.Thm_GlobalTheory_ZH_TwSec_cb_stalkMap
import Theorems.hex_51.hex_be.Thm_GlobalTheory_ZH_TwSec_mg_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.TwSec
variable {k : Type} [Field k] (Φ : FibPre k) (d : ℕ) (α : Φ.E.X)
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution (z : Φ.G.left) (l l' : Φ.N₀.ι) (h : Φ.D.q.left z ∈ Φ.N₀.U l) (h' : Φ.D.q.left z ∈ Φ.N₀.U l') :
    tr (Φ.H d) (𝟙 _) z l l' * mg Φ.D α z (Φ.ch l') =
      Units.map (Φ.D.q.left.stalkMap z).hom.toMonoidHom (cP Φ d α (Φ.D.q.left z) l l') * mg Φ.D α z (Φ.ch l) := by
  have hm : Φ.D.q.left z ∈ Φ.N₀.U l ⊓ Φ.N₀.U l' := ⟨h, h'⟩
  have e : tr (Φ.H d) (𝟙 _) z l l' = tr Φ.N₀ Φ.D.q.left z l l' ^ d :=
    (map_pow _ _ _).trans (congrArg (· ^ d) ((gm_pull (𝟙 _) Φ.D.q.left z _ hm _).trans (by rw [Category.id_comp])))
  rw [e, mg_trans Φ.D α z (Φ.ch l) (Φ.ch l') (Φ.le l h) (Φ.le l' h'), cP, map_mul, map_pow,
    ← cb_stalkMap _ _ _ _ _ _ (Φ.le l h) (Φ.le l' h'), tr, gm_stalkMap _ z _ hm, _root_.mul_assoc]
end GlobalTheory.ZH.TwSec
