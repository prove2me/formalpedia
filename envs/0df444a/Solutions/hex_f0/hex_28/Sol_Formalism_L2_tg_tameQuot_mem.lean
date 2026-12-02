-- Prove2me | solution 1 for Formalism.L2.tg_tameQuot_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:38:12.525815+00:00
-- url     : https://prove2.me/submissions/3f19a166-728c-4a2d-958a-c221b3a5424a

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_87.hex_b5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TypesDefs
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_5e.hex_5a.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLabWD
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_b3.hex_b7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_GlobalDatumRegularityOfTypesCompatibility
import Theorems.hex_90.hex_6d.Thm_Formalism_L2_natCast_g_ne_zero
import Theorems.hex_db.hex_a8.Thm_Formalism_L2_NT_tameQuot_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.N NumberField Polynomial
open Formalism Formalism.L2
open Formalism.L2.NT Formalism.L2.Host
variable (D : D7)
variable {D}
variable {jE : D.host.E →+* Qb}
namespace Formalism.L2
theorem _root_.solution (k : Fin 2) (v : D.nd.PlG k) (d : ℕ) (hd : 0 < d) (y : D.nd.Om)
    (hy : y ^ (D.host.g k ^ d - 1) = ((D.host.g k : ℕ) : D.nd.Om)) :
    (D.ntypes.tg k v) y / y ∈ D.nd.plOm.1 (D.naut.plGw k v) := by
  have h2 : 2 ≤ D.host.g k ^ d :=
    le_trans (D.host.g_prime k).two_le (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp hd) _)
  exact tameQuot_mem _ _ (by omega) (natCast_g_ne_zero k) hy
end Formalism.L2
