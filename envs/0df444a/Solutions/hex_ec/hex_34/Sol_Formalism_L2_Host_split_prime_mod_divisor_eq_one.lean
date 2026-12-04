-- Prove2me | solution 1 for Formalism.L2.Host.split_prime_mod_divisor_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:50:17.332303+00:00
-- url     : https://prove2.me/submissions/430cd0cd-8a3d-4f6f-8391-093664fd0098

import Definitions.hex_df.hex_b1.Def_Formalism_LocalToGlobal_UnitaryNorms_ArtGCut
import Definitions.hex_f8.hex_f1.Def_Formalism_LocalToGlobal_UnitaryNorms_JointCut
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_e5.hex_b3.Def_Formalism_LocalToGlobal_UnitaryNorms_LeastSplitAuxiliaryPrimeThetaChainSpec
import Theorems.hex_4f.hex_a4.Thm_Formalism_MainNotions_AbsolutelyIrreducibleSpan_auxiliary_prime_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions
variable (D : D7)
namespace Formalism.L2.Host
theorem _root_.solution {m : ℕ} (hm : m ∣ AbsolutelyIrreducibleSpan.rPr D * LevelStarExponents.condE D) (h2 : 2 ≤ m) : AbsolutelyIrreducibleSpan.q0 D % m = 1 := by
  have h1 := (AbsolutelyIrreducibleSpan.auxiliary_prime_mem (D := D)).2.1
  rw [← Nat.mod_mod_of_dvd _ hm, h1]
  exact Nat.mod_eq_of_lt (by omega)
end Formalism.L2.Host
