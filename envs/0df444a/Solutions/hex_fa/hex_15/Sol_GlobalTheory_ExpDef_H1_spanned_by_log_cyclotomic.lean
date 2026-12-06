-- Prove2me | solution 1 for GlobalTheory.ExpDef.H1_spanned_by_log_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:10:36.669674+00:00
-- url     : https://prove2.me/submissions/b31a4a40-9d49-42db-91d6-50d151aad159

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_2a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinfStatement
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodDataStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Theorems.hex_ae.hex_f2.Thm_GlobalTheory_ExpDef_exists_scale
import Theorems.hex_4f.hex_82.Thm_GlobalTheory_RingBasics_p_ne_zero
import Theorems.hex_93.hex_11.Thm_GlobalTheory_T_cocycle_eq_log_cyclotomic_smul_add_coboundary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
variable {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
  (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include ha hχ hs
theorem solution {f : GQ l → PadicComplex l} (hf : CocOn (Gj K s) (fun g y => act g y) Set.univ f) :
    ∃ α ∈ Ks K s, ∃ b, ∀ g ∈ Gj K s,
      f g = qC l (logZl l (χ g : ℚ_[l])) * ((α : Om l) : PadicComplex l) + (act g b - b) := by
  obtain ⟨m, hm⟩ := exists_scale K s hf.1
  obtain ⟨_, ⟨α, hα, rfl⟩, -, x, hx⟩ := (GlobalTheory.T.cocycle_eq_log_cyclotomic_smul_add_coboundary l act χ ha hχ K s hs).1
    (fun g => (l : PadicComplex l) ^ m * f g)
    ⟨continuousOn_const.mul hf.1, hm, fun g hg h hh => by
      simp only [hf.2.2 g hg h hh, map_mul, map_pow, map_natCast]; ring⟩
  have hl : (l : PadicComplex l) ^ m ≠ 0 := pow_ne_zero _ GlobalTheory.RingBasics.p_ne_zero
  refine ⟨α / l ^ m, div_mem hα (pow_mem (natCast_mem _ _) _), x / l ^ m, fun g hg => ?_⟩
  have := hx g hg
  have e : ((α / l ^ m : Om l) : PadicComplex l) = (α : PadicComplex l) / l ^ m := by
    change algebraMap (Om l) (PadicComplex l) (α / l ^ m) = algebraMap (Om l) (PadicComplex l) _ / _
    rw [map_div₀, map_pow, map_natCast (algebraMap (Om l) (PadicComplex l))]
  simp only [map_div₀, map_pow, map_natCast, e] at this ⊢
  rw [← mul_div_assoc, ← sub_div, ← add_div, ← this, mul_div_cancel_left₀ _ hl]
