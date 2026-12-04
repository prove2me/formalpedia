-- Prove2me | solution 1 for Formalism.L2.Col.ob2rConj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:33:05.853119+00:00
-- url     : https://prove2.me/submissions/daa0e2b0-0988-40bf-8935-f963be7ef0c0

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n c : ℕ} (L : Matrix (Fin (n + c)) (Fin (n + c)) E) (l s : Fin (n + c)) :
    ob2rConj q n c L l s = (q : E) ^ LocE.scE n (fun i => i + 1) l.1 * L l s * ((q : E) ^ LocE.scE n (fun i => i + 1) s.1)⁻¹ := by
  unfold ob2rConj
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
end Formalism.L2.Col
