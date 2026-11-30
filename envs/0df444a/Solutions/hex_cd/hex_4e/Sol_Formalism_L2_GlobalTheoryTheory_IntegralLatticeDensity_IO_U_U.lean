-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.U_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:25:10.420484+00:00
-- url     : https://prove2.me/submissions/4b0fa923-bbd0-44c6-a3da-617ac799538e

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_27.hex_82.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SquareEqDiagOfQuadraticEven
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Theorems.hex_f0.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_left
import Theorems.hex_27.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_herm
import Theorems.hex_9f.hex_2d.Thm_Formalism_HermitianLattices_WeilRepresentation_heisenberg_cocycle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Classical
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
theorem _root_.solution (T : Tor D) (x y : VC D N N') (G : VC D N N' → ℂ) (z : VC D N N') :
    U D T x (U D T y G) z = cf T x y * U D T (x + y) G z :=
  Formalism.HermitianLattices.WeilRepresentation.heisenberg_cocycle _ (Hf D T) (Hf_add_left T) (Hf_herm T) G x y z
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
