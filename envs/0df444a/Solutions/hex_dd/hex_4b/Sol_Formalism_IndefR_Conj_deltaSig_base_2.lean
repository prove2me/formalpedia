-- Prove2me | solution 2 for Formalism.IndefR.Conj.deltaSig_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:36:35.47064+00:00
-- url     : https://prove2.me/submissions/c52ddad7-99fc-4ab6-b273-a0522cc28401

import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_b2.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteReal_IsThPKernelSigBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Conj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {m n : ℕ} (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ) :
    deltaSig (m := m) (n := n) (baseLab D) p q ap am = Datum.delta p q ap am := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
