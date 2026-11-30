-- Prove2me | solution 1 for Formalism.IndefR.Fock.DeltaPf.PmEq.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:46.377427+00:00
-- url     : https://prove2.me/submissions/a8d556fd-1ec2-4bf5-8b6f-356d2c3ec4bb

import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_f7.hex_f9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HookBound
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.DeltaPf
open Formalism.REAL
namespace Formalism.IndefR.Fock.DeltaPf
namespace PmEq
theorem _root_.solution {R : Type*} [Ring R] {f g f' g' : R} (h : PmEq f g) (h' : PmEq f' g') : PmEq (f * f') (g * g') := by
  unfold PmEq at *
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (mul_neg _ _)
  · exact Or.inr (neg_mul _ _)
  · exact Or.inl (neg_mul_neg _ _)
end PmEq
end Formalism.IndefR.Fock.DeltaPf
