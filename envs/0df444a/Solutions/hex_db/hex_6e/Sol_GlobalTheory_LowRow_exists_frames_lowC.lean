-- Prove2me | solution 1 for GlobalTheory.LowRow.exists_frames_lowC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:50.304259+00:00
-- url     : https://prove2.me/submissions/60e08f02-1aa5-41ed-928b-9102ba0bb068

import Mathlib
import Definitions.hex_54.hex_ba.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_MassNumeric
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_72.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearLift
import Definitions.hex_90.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelCOfInnerProductFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
noncomputable section
open GlobalTheory GlobalTheory.LowRow
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.LowRow
theorem _root_.solution {F : Face D A} (hR : GlobalTheory.Hk3.Core R F) (i : Fin D.R.m) :
    ∃ Fr : Frames (Wc D i), IsFrames (Wc D i) Fr ∧ ∃ mR : ∀ ρ, Measure (Upq (Wc D i) ρ), ∀ ρ, Lev.IsMinf (mR ρ) := by
  obtain ⟨⟨Fr, h1⟩, h2⟩ := (hR.models.νW i).1.2.2 R.θ hR.models.inf
  exact ⟨Fr, h1, (h2 Fr h1).1⟩
end GlobalTheory.LowRow
