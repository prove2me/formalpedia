-- Prove2me | solution 1 for GlobalTheory.TwInputs.Move.BaseRel.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T06:23:22.339143+00:00
-- url     : https://prove2.me/submissions/9b9bcff0-6b75-4a36-8d3a-c05b261f028b

import Mathlib
import Definitions.hex_75.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SameSetup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsClassSystem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open Formalism.L2.Host (embLL0 CharFrame)
open GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.Move
variable {D D' : D7}
namespace GlobalTheory.TwInputs.Move
namespace BaseRel
theorem _root_.solution {S T : HSp D} {B B' : Base S T} (r : BaseRel B B') : B = B' := by
  ((
    obtain ⟨hr_mx, ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _, _, _, _⟩, _, _⟩ := B
    obtain ⟨hr'_mx, ⟨_, _, _, _, _, _, _, _, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _, _, _, _⟩, _, _⟩ := B'
    obtain ⟨⟨f1_mx, f2_mx, f3_mx, f4_mx, f5_mx, f6_mx, f7_mx, f8_mx, f9_mx, f10_mx⟩, ⟨g1_mx, g2_mx, g3_mx⟩, ⟨d1_mx, d2_mx, d3_mx⟩, ⟨w1_mx, w2_mx, w3_mx, w4_mx, w5_mx, w6_mx⟩, m1_mx, m2_mx⟩ := r
    dsimp only at f1_mx f2_mx f3_mx f4_mx f5_mx f6_mx f7_mx f8_mx f9_mx f10_mx g1_mx g2_mx g3_mx d1_mx d2_mx d3_mx w1_mx w2_mx w3_mx w4_mx w5_mx w6_mx m1_mx m2_mx
    subst f1_mx f2_mx f3_mx f4_mx f5_mx f6_mx f7_mx f8_mx f9_mx f10_mx g1_mx g2_mx g3_mx d1_mx d2_mx d3_mx w1_mx w2_mx w3_mx w4_mx w5_mx w6_mx m1_mx m2_mx))
  rfl
end BaseRel
end GlobalTheory.TwInputs.Move
