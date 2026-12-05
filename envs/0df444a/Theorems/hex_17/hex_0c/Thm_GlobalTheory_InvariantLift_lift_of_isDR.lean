-- Prove2me | Theorems.hex_17.hex_0c.Thm_GlobalTheory_InvariantLift_lift_of_isDR
-- name    : GlobalTheory.InvariantLift.lift_of_isDR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:57:26.723044+00:00
-- url     : https://prove2.me/theorems/170cba53-92fd-5aa6-bdcd-92bb727a544b
-- title:
--   Invariant Lift: lift of is DR
-- statement:
--   The Invariant Lift construction uses the lift of is DR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L675-L712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L675-L712

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc

theorem GlobalTheory.InvariantLift.lift_of_isDR {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (LT : LocTied l P AI)
    (J : ThetaL P AI) (K' : FinExt l) {LL O G : Type} [Field LL] [CommRing O] [Algebra ℚ_[l] LL]
    [Algebra O LL] [Algebra ℤ_[l] O] [TopologicalSpace LL] [Group G] [TopologicalSpace G]
    [IsTopologicalRing LL] [IsModuleTopology ℚ_[l] LL] [FiniteDimensional ℚ_[l] LL]
    [Module.Finite ℤ_[l] O]
    (hc : ∀ c, algebraMap O LL (algebraMap ℤ_[l] O c) = algebraMap ℚ_[l] LL (algebraMap ℤ_[l] ℚ_[l] c))
    (hd : ∀ c : LL, ∃ (z : ℚ_[l]) (a : O), c = z • algebraMap O LL a)
    (f : ↥(GK K') →* G) (hf : Continuous f) (T : LocLat G ℚ_[l] LL O) (h5 : TateFilteredInvariants (P.PD K'))
    (hdR : IsDR (P.PD K') (resRep ℤ_[l] f hf T).ρ) (a e b : ℤ) (hae : a ≤ e) (heb : e ≤ b)
    (p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e)
    (hp : ∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) :
    letI : Module ℤ_[l] ↥T.L.T := Module.compHom ↥T.L.T (algebraMap ℤ_[l] O)
    ∀ (ρT : ↥(GK K') →* (↥T.L.T →ₗ[ℤ_[l]] ↥T.L.T)), (∀ g t, (ρT g t : T.V) = T.ρ (f g) (t : T.V)) →
    ∀ z : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e, (∀ g, repQ AI (GK K') ρT a e g z = z) →
      ∃ (k : ℕ) (x : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a b),
        (∀ g, repQ AI (GK K') ρT a b g x = x) ∧ LinearMap.lTensor ↥T.L.T p x = (l : ℤ_[l]) ^ k • z := by sorry
