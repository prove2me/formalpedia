-- Prove2me | solution 1 for Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame.bd4_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:10:33.229186+00:00
-- url     : https://prove2.me/submissions/7fb27de5-673d-4db0-b41e-f7eb72313e1e

import Definitions.hex_89.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_FrobStep
import Definitions.hex_eb.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_HermitianBlockFrames_Assembly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top Formalism.L2.Th1.Top.FrP Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
open Formalism.L2.Th1.Top.FrP
variable {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
theorem _root_.solution {R S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0) (P : Matrix n n R) :
    (bd4 P).map f = bd4 (P.map f) := by
  ext x y
  simp only [Matrix.map_apply, bd4]
  split_ifs
  · rfl
  · exact hf
end Formalism.L2.Th1.Top.FrP.UnitaryGroupMassFormula.HermFrame
