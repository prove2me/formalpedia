-- Prove2me | solution 1 for Formalism.L2.Col.qth_exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T18:41:12.723592+00:00
-- url     : https://prove2.me/submissions/8a26aeed-6148-4fe7-9c82-89e856c5855f

import Definitions.hex_06.hex_6a.Def_Formalism_LocalToGlobal_Columns_TwQLevU
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_cd.hex_a0.Def_Formalism_LocalToGlobal_Columns_QthExistsBound
import Theorems.hex_2b.hex_dd.Thm_Formalism_L2_Th1_D_Pair_exp_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E))
namespace Formalism.L2.Col
theorem _root_.solution (x : E) : ∃ k : ℕ, P.valuation E x ≤ WithZero.exp (k : ℤ) := by
  by_cases hx : P.valuation E x = 0
  · exact ⟨0, by rw [hx]; exact zero_le'⟩
  · refine ⟨(WithZero.log (P.valuation E x)).toNat, ?_⟩
    conv_lhs => rw [← WithZero.exp_log hx]
    exact WithZero.exp_le_exp.2 (Int.self_le_toNat _)
end Formalism.L2.Col
