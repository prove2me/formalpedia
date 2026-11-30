-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm.holoOn_transv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:04:14.467383+00:00
-- url     : https://prove2.me/submissions/d147daaf-ac79-49ff-8c79-c973ba5069e5

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_88.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TwistedAtlasCompatibilityStatement
import Definitions.hex_0a.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HoloOnDivCongr
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_63.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EqOfOrbitNormal
import Theorems.hex_f2.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_mul__bac6250a7378
import Theorems.hex_24.hex_a8.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_add__3e861d4a63bd
import Theorems.hex_57.hex_b9.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_const__34f0c33310f3
import Theorems.hex_1b.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_LForm_holoOn_sum__eaadfd81ea30
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
theorem _root_.solution {N : ℕ} {V : Set X} {h : X → Matrix (Fin N) (Fin N) ℂ} {t : X → ℂ}
    (hh : ∀ a b, A.HoloOn V fun y => h y a b) (ht : A.HoloOn V t) (cb ca : Fin N) (a b : Fin N) :
    A.HoloOn V fun y => (h y * (1 + Matrix.single cb ca (t y))) a b := by
  simp only [Matrix.mul_apply]
  refine holoOn_sum' _ fun c => holoOn_mul' (hh _ _) ?_
  simp only [Matrix.add_apply, Matrix.single_apply]
  refine holoOn_add' (holoOn_const' _ _) ?_
  by_cases e : cb = c ∧ ca = b
  · simpa only [if_pos e] using ht
  · simpa only [if_neg e] using holoOn_const' V 0
end GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.LForm
