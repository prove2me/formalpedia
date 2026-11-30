-- Prove2me | solution 1 for GlobalTheory.T.formal_module_action_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:23:15.431861+00:00
-- url     : https://prove2.me/submissions/2bad08c6-92d8-42d7-a33b-fe565c112b27

import Mathlib
import Definitions.hex_b3.hex_52.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLaws
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_1a.hex_04.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalModuleActionLawsStatement
import Theorems.hex_c9.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Conj_NatAct_act_nat_iterated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O), B.A.act 0 = 0 ∧ (∀ n : ℕ, B.A.act ((n + 1 : ℕ) : O) = B.G.add (B.A.act (n : O)) (pt R d 0)) ∧ (∀ a b, comp1 (B.A.act a) (B.A.act b) = comp1 (B.A.act b) (B.A.act a)) ∧ ∀ n, AxOne (pow1 B n) ∧ AxOne (pow2 B n) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Conj.NatAct.act_nat_iterated | exact GlobalTheory.CompanionTheory.Ar.Conj.NatAct.act_nat_iterated | (intros; apply GlobalTheory.CompanionTheory.Ar.Conj.NatAct.act_nat_iterated <;> assumption)
end _root_.GlobalTheory.T
