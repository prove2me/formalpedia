-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData.sep_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:57:04.981873+00:00
-- url     : https://prove2.me/submissions/8fffd9be-11c1-4d33-a53a-9128c6963855

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_UnfDefs
import Definitions.hex_78.hex_cd.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_BesPerSt
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_aa.hex_3c.Def_Development_AutomorphicSpectrum_ParallelStatements_FiniteSums_BesselPeriodFreeData

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv Formalism.IndefR.Mi
  Formalism.IndefR.Mult MeasureTheory Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
variable {D : D7}
variable {u : D.what₂.Word}
variable {R : RealData D u} (a : RealVec R → (∀ j, Ginf D j) → ℂ) (p : ∀ fd : FreeData R, (∀ j, GfC (fd.Y j)) → ℂ)
namespace GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
theorem _root_.solution {a' : RealVec R → (∀ j, Ginf D j) → ℂ} {p' : ∀ fd : FreeData R, (∀ j, GfC (fd.Y j)) → ℂ}
    (h : IsSep a p) (h' : IsSep a' p') (hQ : ∃ fd : FreeData R, fd.OK ∧ ∃ da x y, fd.Q da x y ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ da x, a' da x = c * a da x := by
  obtain ⟨fd, hfd, da, x, y, hne⟩ := hQ
  have h1 : p fd y ≠ 0 := fun h0 => hne (by rw [h.2 fd hfd, h0, mul_zero])
  have h2 : p' fd y ≠ 0 := fun h0 => hne (by rw [h'.2 fd hfd, h0, mul_zero])
  refine ⟨p fd y / p' fd y, div_ne_zero h1 h2, fun da' x' => ?_⟩
  have := (h.2 fd hfd da' x' y).symm.trans (h'.2 fd hfd da' x' y)
  field_simp
  linear_combination -this
end GlobalTheory.CompanionTheory.IndefiniteRowSideFullHecke.BesselPeriodFreeData
