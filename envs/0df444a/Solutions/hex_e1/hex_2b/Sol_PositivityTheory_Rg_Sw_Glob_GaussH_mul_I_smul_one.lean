-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.GaussH.mul_I_smul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:57:13.421772+00:00
-- url     : https://prove2.me/submissions/55aa213b-69aa-456e-89e9-6c882ac1acb9

import Definitions.hex_a0.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussI
import Definitions.hex_d0.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_GaussJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder
open Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.GaussH
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.Glob.GaussH
theorem _root_.solution (X : Matrix (Fin n) (Fin n) ℂ) : X * (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) = Complex.I • X := by
  rw [Matrix.mul_smul, Matrix.mul_one]
end PositivityTheory.Rg.Sw.Glob.GaussH
