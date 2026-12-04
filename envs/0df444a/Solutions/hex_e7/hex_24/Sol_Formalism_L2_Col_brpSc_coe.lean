-- Prove2me | solution 1 for Formalism.L2.Col.brpSc_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:56:36.45786+00:00
-- url     : https://prove2.me/submissions/d32a9a38-24c0-450f-8332-33f5fd1e644e

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (K : Type) [Field K] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (t : Kˣ) : ((brpSc K t : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = (t : K) • 1 := by
  show algebraMap K (Matrix (Fin n) (Fin n) K) (t : K) = _
  exact Algebra.algebraMap_eq_smul_one _
end Formalism.L2.Col
