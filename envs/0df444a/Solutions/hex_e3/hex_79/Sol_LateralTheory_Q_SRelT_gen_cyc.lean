-- Prove2me | solution 1 for LateralTheory.Q.SRelT.gen_cyc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:46:52.664167+00:00
-- url     : https://prove2.me/submissions/c2b73fcd-d5ea-413f-8722-d3a637f600dd

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_4a.hex_42.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SZcTPf
import Definitions.hex_7e.hex_5f.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SChainPf
import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Theorems.hex_6b.hex_00.Thm_LateralTheory_Q_SRelT_step
import Theorems.hex_04.hex_d5.Thm_LateralTheory_Q_SRelT_groupHomology_zero_zmod_trivial_rep_generated_by_one
import Theorems.hex_2a.hex_74.Thm_LateralTheory_Q_SRelT_gen_triv
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.Q LateralTheory.Q.SRelT
open UpperTheory.V.ZK
open CategoryTheory Limits groupHomology
namespace LateralTheory.Q.SRelT
theorem _root_.solution (r : ℕ) {G : Type} [Group G] [Finite G] {q : ℕ} [NeZero q] (p : G →* Multiplicative (ZMod q))
    (hp : Function.Bijective p) (n : ℕ) : Gen (groupHomology (Rep.trivial (ZMod r) G (ZMod r)) n) 1 := by
  have : Subsingleton p.ker := by
    rw [(MonoidHom.ker_eq_bot_iff p).2 hp.1]; infer_instance
  have hs := step (ZMod r) p hp.2
  induction n using Nat.twoStepInduction with
  | zero => exact groupHomology_zero_zmod_trivial_rep_generated_by_one r G
  | one => exact hs.1 0 1 (gen_triv _ _ 0) (groupHomology_zero_zmod_trivial_rep_generated_by_one r _)
  | more n ih _ => exact hs.2 n 0 0 1 (gen_triv _ _ _) (gen_triv _ _ _) ih
end LateralTheory.Q.SRelT
