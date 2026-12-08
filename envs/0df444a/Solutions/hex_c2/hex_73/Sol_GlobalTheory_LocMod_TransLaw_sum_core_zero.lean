-- Prove2me | solution 1 for GlobalTheory.LocMod.TransLaw.sum_core_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T00:03:00.834661+00:00
-- url     : https://prove2.me/submissions/feceefbd-dd65-4038-ac15-b2981d91a348

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocMod_TransLaw_pr_mul
import Theorems.hex_4c.hex_41.Thm_GlobalTheory_LocMod_TransLaw_pr_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {σ : ℕ} (B : BesLev D σ)
variable {B} {s : k} {n : Type} [Fintype n] [DecidableEq n] {c : ℕ} {FA : Frame k B.A.rank n}
  {FV : Frame k B.V.rank (n ⊕ Fin c)}
namespace GlobalTheory.LocMod.TransLaw
theorem _root_.solution {m : ℕ} {Q : Matrix (Fin m) (Fin B.V.rank) D.host.E} (hQ : Q * (B.d.i₀ * B.o.iA) = 0) (i : Fin m)
    (a : n) : ∑ x, p.pr (Q i x) * ((B.d.i₀ * B.o.iA).map p.pr * FA.β) x a = 0 := by
  change (Q.map p.pr * ((B.d.i₀ * B.o.iA).map p.pr * FA.β)) i a = 0
  rw [← Matrix.mul_assoc, ← pr_mul, hQ, Matrix.map_zero _ (pr_zero p), Matrix.zero_mul, Matrix.zero_apply]
end GlobalTheory.LocMod.TransLaw
