-- Prove2me | solution 1 for GlobalTheory.MomT.HalfIncl.nat_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:28:23.365618+00:00
-- url     : https://prove2.me/submissions/afa06529-d2a1-4c89-ade6-e56592a05df7

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.HalfIncl
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
variable [Module E W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.MomT.HalfIncl
theorem _root_.solution {Q : HeightOneSpectrum (𝓞 E)} {n p : ℕ} (h : Nat.Coprime n p) (hp : (p : 𝓞 E) ∈ Q.asIdeal) :
    (n : 𝓞 E) ∉ Q.asIdeal := fun hn => by
  obtain ⟨u, v, huv⟩ : IsCoprime (n : 𝓞 E) (p : 𝓞 E) := h.cast
  exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (huv ▸ Q.asIdeal.add_mem (Q.asIdeal.mul_mem_left _ hn) (Q.asIdeal.mul_mem_left _ hp)))
end GlobalTheory.MomT.HalfIncl
