-- Prove2me | solution 1 for GlobalTheory.EX.HostGood.pde_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:46:24.196049+00:00
-- url     : https://prove2.me/submissions/2817ab5c-a061-49f9-9a66-19a2bb22c94f

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_5b.hex_c9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_Analytic
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_EX_mod_of_mod_lcm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
variable {R : Ranks}
private theorem one_lt_modulus (H : Host R) : 1 < H.QS * H.q * H.d :=
  lt_of_lt_of_le H.hyp.2.1.one_lt (Nat.le_mul_of_pos_left _ (Nat.mul_pos H.QS_pos H.hyp.1.pos))
section From
variable {C : FC} {p : Pt C} {H : Host R} {a b : R.A → ℤ} {M : ℕ} {c : Fin M → Fin (R.k - 2) → Bool} {u0 : ℕ}
end From
end GlobalTheory.EX
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.GlobalTheoryTheory NumberField
variable {R : Ranks}
namespace GlobalTheory.EX
namespace HostGood
theorem _root_.solution {s : Scale} {C8 C5 c6 Cb : ℝ} {H : Host R} {q0 : ℕ} (h : HostGood s C8 C5 c6 Cb H q0) :
    H.pde % (H.QS * H.q * H.d) = 1 ∧ H.pde' % (H.QS * H.q * H.d) = 1 :=
  ⟨(mod_of_mod_lcm (one_lt_modulus H) h.2.2.2.2.2.2.2.2.2.2.2.1.1).2, (mod_of_mod_lcm (one_lt_modulus H) h.2.2.2.2.2.2.2.2.2.2.2.1.2).2⟩
end HostGood
end GlobalTheory.EX
