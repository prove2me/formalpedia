-- Prove2me | solution 1 for Formalism.L2.Fam.ThC.cont_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:04:08.854484+00:00
-- url     : https://prove2.me/submissions/9c9cb307-8964-47d1-b612-61132d515925

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.Fam.ThC
theorem _root_.solution {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {m n : ℕ} (c : R)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    Continuous fun x : Matrix (Fin m) (Fin n) R => c • (A * x * B) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul c
end Formalism.L2.Fam.ThC
