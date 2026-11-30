-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.powSpan_locFree_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:56:28.679293+00:00
-- url     : https://prove2.me/submissions/e07865ce-b2bb-421a-b5bd-1a5d2e212971

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_6c.hex_64.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPowspan
import Definitions.hex_df.hex_48.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowSpanLocFreeBaseChange
import Theorems.hex_da.hex_34.Thm_PositivityTheory_Xgn_t_powspan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ {o Ω C : Type} [CommRing o] [Field Ω] [Field C] [Algebra o Ω] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (R : Subalgebra o Ω) (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ (p : ℕ) (X : AddSubgroup Ω), LocFree R 1 X → LocFree R 1 (powSpan R p X) ∧ powSpan RC p (spanOver RC (algebraMap Ω C '' X)) = spanOver RC (algebraMap Ω C '' powSpan R p X) :=
  @PositivityTheory.Xgn.t_powspan
end GlobalTheory.CompanionTheory.Ar.Num
