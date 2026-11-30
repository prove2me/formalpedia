-- Prove2me | solution 1 for Formalism.L2.Col.mti_map_bidet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:04:14.114858+00:00
-- url     : https://prove2.me/submissions/d40f6e9d-9382-4392-b4ec-0438f8523a69

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
import Theorems.hex_0a.hex_fe.Thm_Formalism_L2_Col_mti_map_initMinor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {r m Kk : ℕ} (sz : Fin Kk → ℕ) (hsz : ∀ k, sz k ≤ m) (I : ∀ k, Fin (sz k) → Fin r) :
    map s (Formalism.GradedWeylDivisibility.bideterminant K sz hsz I : MvPolynomial (Fin r × Fin m) K) = Formalism.GradedWeylDivisibility.bideterminant K' sz hsz I := by
  unfold Formalism.GradedWeylDivisibility.bideterminant
  rw [map_prod]
  exact Finset.prod_congr rfl fun k _ => mti_map_initMinor s (I k) (hsz k)
end Formalism.L2.Col
