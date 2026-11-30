-- Prove2me | solution 1 for GlobalTheory.FramePull.basis_of_retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:46:13.685163+00:00
-- url     : https://prove2.me/submissions/5b714533-fbbf-404e-8151-915090f167b8

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
import Theorems.hex_a3.hex_47.Thm_GlobalTheory_FramePull_exists_isPull
import Theorems.hex_20.hex_fd.Thm_GlobalTheory_FramePull_IsPull_retract
import Theorems.hex_01.hex_42.Thm_GlobalTheory_FramePull_lin_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S : Scheme.{0}} {G : Over S} {L : LB G.left} {N : ℕ}
namespace GlobalTheory.FramePull
theorem _root_.solution {T T' : Over S} {p : T' ⟶ T} {e : T ⟶ T'} (he : e ≫ p = 𝟙 T) {n : ℕ}
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) T)} {b' : Fin n → LB.Sec (LPow G L (N : ℤ) T')}
    (hb : ∀ i, IsPull p (b i) (b' i)) (H : BasisAlong G L N (𝟙 T') b') : BasisAlong G L N (𝟙 T) b := by
  intro s
  obtain ⟨s', hs⟩ := exists_isPull p s
  obtain ⟨c, hc, hu⟩ := H s'
  refine ⟨_, lin_pull e (fun i => (hb i).retract he) (hs.retract he) hc, fun c' hc' => ?_⟩
  rw [← hu _ (lin_pull p hb hs hc')]
  funext i
  have : p.left.appTop ≫ e.left.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, ← Over.comp_left, he, Over.id_left, Scheme.Hom.id_appTop]
  exact (congrArg (fun q => q.hom (c' i)) this).symm
end GlobalTheory.FramePull
