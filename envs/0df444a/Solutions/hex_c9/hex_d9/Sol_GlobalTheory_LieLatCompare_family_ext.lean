-- Prove2me | solution 1 for GlobalTheory.LieLatCompare.family_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:00:58.026005+00:00
-- url     : https://prove2.me/submissions/22c8fc8e-39cb-4b2c-8569-c6b7d62f1ee1

import Mathlib
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankLin
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_3c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEquivOfIsGrpPullback
import Definitions.hex_b0.hex_2d.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_EigenLatticeRankLie
import Definitions.hex_ae.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTangentChartOfIsUnivChart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.LieLatCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Chart GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeRankLie
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (OAct Host Datum SAB SABMap DetCond LieMult IsLieEigen epsPt epsScale Sp)
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {G : Over (Spec (CommRingCat.of R))} [GrpObj G] {n : ℕ}
  {x : ∀ m : ℕ, sp (R₀ := R) (JetR R (Fin n) m) ⟶ G}
variable {S : Type} [CommRing S] [Algebra R S]
namespace GlobalTheory.LieLatCompare
theorem _root_.solution {F F' : (Fin n → S) → (sp (R₀ := R) (DualNumber S) ⟶ G)}
    (a : ∀ c c', F (c + c') = F c * F c') (a' : ∀ c c', F' (c + c') = F' c * F' c')
    (s : ∀ (r : S) c, F (r • c) = spMap (scaleOver R r) ≫ F c)
    (s' : ∀ (r : S) c, F' (r • c) = spMap (scaleOver R r) ≫ F' c)
    (h : ∀ c : Fin n → R, F (algebraMap R S ∘ c) = F' (algebraMap R S ∘ c)) (c : Fin n → S) : F c = F' c := by
  classical
  have h0 : F 0 = F' 0 := by
    have := h 0
    rwa [show algebraMap R S ∘ (0 : Fin n → R) = 0 from funext fun _ => map_zero _] at this
  induction c using Pi.single_induction with
  | zero => exact h0
  | add c c' hc hc' => rw [a, a', hc, hc']
  | single i r =>
    have e : (Pi.single i r : Fin n → S) = r • (algebraMap R S ∘ (Pi.single i 1 : Fin n → R)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rw [e, s, s', h]
end GlobalTheory.LieLatCompare
