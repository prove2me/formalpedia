-- Prove2me | solution 1 for GlobalTheory.HWL.Rational.tilt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:16:54.22365+00:00
-- url     : https://prove2.me/submissions/7348da0a-1f4f-4284-9729-c925fbbdccbb

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_6f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicClosed
import Definitions.hex_41.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodOfComplete
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_d7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocycleTwistCoboundaryOnBall
import Definitions.hex_d2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NearPiSepComplete
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
import Definitions.hex_d6.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedSubringTensorWittSaturatedComplete
import Definitions.hex_7a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisFixedTensorWittCompletePiAdicModEll
import Definitions.hex_84.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusConstantsPiAdicFiltrationModEll
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltInvariantApproxByEpsilonRootsClosure
import Definitions.hex_74.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedByCyclotomicKernelEtalePhiSolutionMemWach

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.Cyc
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Rational
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} {K : FinExt l} {s : ℕ}
  {LL : FinExt l}
variable {Γ : GamS P K s LL} {R : WSer Γ}
namespace GlobalTheory.HWL.Rational
theorem _root_.solution (I : IoS AI R) (hW : IoW I) (c : Om l) (hc : c ∈ K0 K) (m : ℕ) (hm : 0 < m)
    (hl : ¬ l ∣ m) (hcm : c ^ m = 1) (x : OCb l) (ht : IsTiltOf c m x) :
    ∃ e, I.ioE e = fW LL (WittVector.teichmuller l x) := by
  have hint : ∀ i, Γ.emb i ⟨c, hc⟩ ∈ OL LL := fun i => by
    refine IsIntegral.of_pow hm ?_
    rw [← map_pow, show (⟨c, hc⟩ : ↥(K0 K)) ^ m = 1 from Subtype.ext hcm, map_one]
    exact isIntegral_one
  have h1 := hW ⟨c, hc⟩ m hm hl hcm x ht (fun i => ⟨_, hint i⟩) fun _ => rfl
  exact ⟨_, (I.ioE_ext _).trans (congrArg (inclR LL) h1)⟩
end GlobalTheory.HWL.Rational
