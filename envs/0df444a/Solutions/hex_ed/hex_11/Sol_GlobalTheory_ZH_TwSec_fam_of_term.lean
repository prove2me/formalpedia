-- Prove2me | solution 1 for GlobalTheory.ZH.TwSec.fam_of_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:21:20.239533+00:00
-- url     : https://prove2.me/submissions/15e1224b-c124-42d5-bcd0-224982d84e23

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_fc.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PureWeightSectionToTwistedPolarisationPower
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d9.hex_b3.Thm_GlobalTheory_ZH_TwSec_gs_sec
import Theorems.hex_c8.hex_d1.Thm_GlobalTheory_ZH_TwSec_stalkMap_inj
import Theorems.hex_69.hex_75.Thm_GlobalTheory_ZH_TwSec_gs_term
import Theorems.hex_de.hex_3f.Thm_GlobalTheory_ZH_TwSec_tr_mg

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
variable {Φ d α}
namespace GlobalTheory.ZH.TwSec
theorem _root_.solution {φ : (Φ.H d).Sec} {w : ∀ l, Γ(Φ.E.B.left, Φ.N₀.U l)} (h : ∀ l : Φ.N₀.ι, φ.f l = term Φ d α l (w l)) :
    Fam Φ.N₀.U (cP Φ d α) w := by
  intro y l l' hl hl'
  obtain ⟨z, rfl⟩ := Φ.D.q_surjective.surj y
  have := Φ.D.q_flat
  have e := gs_sec φ (𝟙 _) z (i := l) (j := l') hl hl'
  erw [h l, h l'] at e
  rw [gs_term Φ d α l _ z hl, gs_term Φ d α l' _ z hl', mul_left_comm, ← Units.val_mul, tr_mg Φ d α z l l' hl hl',
    Units.val_mul, ← _root_.mul_assoc] at e
  refine stalkMap_inj Φ.D.q.left z ?_
  rw [map_mul, mul_comm]
  exact (Units.mul_left_inj _).1 e
end GlobalTheory.ZH.TwSec
