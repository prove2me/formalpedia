-- Prove2me | solution 1 for GlobalTheory.FlagBasis.GramLift.idem_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:29:56.893989+00:00
-- url     : https://prove2.me/submissions/8ee33a0d-5e5b-4d2e-877b-d4ae2ccb1997

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutation
import Theorems.hex_48.hex_4a.Thm_GlobalTheory_FlagBasis_GramLift_Z_of_eq
import Theorems.hex_ac.hex_82.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Z_sub
import Theorems.hex_c6.hex_46.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Qs
import Theorems.hex_22.hex_e5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FlagBasis GlobalTheory.FlagBasis.GramLift
open Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst) (g : ℕ)
namespace GlobalTheory.FlagBasis.GramLift
theorem _root_.solution {z0 : VA I} {ew : (I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)} (hz : z0 ∈ I.Lf) (hzz : ZMod' I g (hA I z0 z0 + 1))
    (hint : ew ∈ IntAf I.F I.E) (hfull : ∀ y ∈ I.Lf, (1 - ew - sigA I ew) • y ∈ mL I g) :
    ZMod' I g (1 - ew - sigA I ew) := by
  have hc : (1 - ew - sigA I ew) ∈ IntAf I.F I.E := sub_mem (sub_mem (one_mem _) hint) (sigA_mem I hint)
  have h1 : ZMod' I g (hA I z0 ((1 - ew - sigA I ew) • z0)) := mL_Qs I g hz (hfull z0 hz)
  rw [hA_smul_right] at h1
  exact Z_of_eq I g (by ring) (Z_sub I g (Z_smul I g hc hzz) h1)
end GlobalTheory.FlagBasis.GramLift
