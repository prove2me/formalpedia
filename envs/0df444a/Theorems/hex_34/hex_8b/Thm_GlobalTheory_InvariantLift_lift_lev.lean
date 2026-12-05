-- Prove2me | Theorems.hex_34.hex_8b.Thm_GlobalTheory_InvariantLift_lift_lev
-- name    : GlobalTheory.InvariantLift.lift_lev
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:57:26.847822+00:00
-- url     : https://prove2.me/theorems/348b390a-0962-56c3-8beb-344c17efadb9
-- title:
--   Invariant Lift: lift lev
-- statement:
--   The Invariant Lift construction uses the lift lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L714-L740
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L714-L740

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

theorem GlobalTheory.InvariantLift.lift_lev {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (LT : LocTied l P AI)
    (J : Nonempty (ThetaL P AI)) (HW : LocHW l P) (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (a e b : ℤ) (j : ℕ)
    (hle : Gj K j ≤ GK K) (hj : s ≤ j) (hae : a ≤ e) (heb : e ≤ b)
    (h5 : TateFilteredInvariants (P.PD (lev K j))) (h7 : fontCore (P.PD (lev K j)))
    (hcr : finrank ↥LL.1 ↥(⨅ g : (HW.W K s LL h).GKs,
        LinearMap.ker (actVB (P.PD K) T.ρ (g : ↥(GK K)) - LinearMap.id)) =
      finrank ℚ_[l] ↥(K0 K) * finrank ↥LL.1 T.V)
    (p : Qab (AinfSub l) (xiU AI) a b →ₗ[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e)
    (hp : ∀ x, p (Submodule.Quotient.mk x) = Submodule.Quotient.mk x) :
    letI := zlMod LL T
    ∀ z : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a e,
      (∀ g, repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a e g z = z) →
      ∃ (k : ℕ) (x : ↥T.L.T ⊗[ℤ_[l]] Qab (AinfSub l) (xiU AI) a b),
        (∀ g, repQ AI (Gj K j) ((actTZ LL T).comp (Subgroup.inclusion hle)) a b g x = x) ∧
        LinearMap.lTensor ↥T.L.T p x = (l : ℤ_[l]) ^ k • z := by sorry
