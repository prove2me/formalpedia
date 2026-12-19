-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.fil_lev_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T02:01:16.39951+00:00
-- url     : https://prove2.me/submissions/2c4f373d-6a3b-4ee1-885f-6318fafe20bb

import Mathlib
import Definitions.hex_20.hex_13.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_CrystallineFirstChernLevelCompat
import Definitions.hex_dd.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DividedPowerReduction_CoefficientReductionFirstChernClassTateTwist
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_c1.hex_a0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_IsProperOfProj
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_16.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_fil_lev
import Theorems.hex_3b.hex_88.Thm_CrystallineSemistableComparison_Pb_Kap_pdP_B_bot
import Theorems.hex_2c.hex_7e.Thm_CrystallineSemistableComparison_Pb_Kap_quoM_bMap
import Theorems.hex_c7.hex_36.Thm_CrystallineSemistableComparison_Pb_Kap_cg_lift
import Theorems.hex_a9.hex_76.Thm_CrystallineSemistableComparison_Pb_Kap_unit_B
import Theorems.hex_34.hex_12.Thm_CrystallineSemistableComparison_Pb_basisB
import Theorems.hex_89.hex_d1.Thm_CrystallineSemistableComparison_Pb_m_fin
import Theorems.hex_78.hex_08.Thm_CrystallineSemistableComparison_Pb_red_fil
import Theorems.hex_1a.hex_2b.Thm_CrystallineSemistableComparison_Pb_toSome_redM
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_06.hex_34.Thm_GlobalTheory_Diag_dualBasis_repr
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_39.hex_5b.Thm_GroundTheory_PAdicHodge_Moves_pow
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_97.hex_30.Thm_period_ring_base_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 6000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {m : ℕ} {L : Lev (per l K) m} (hL : L.Good)
  (d : ∀ n, RedIn (B.DD false (PAlg.base l) n) (B.κb (okToOC l K) false n) L.γ l n)
  (hc : ∀ n (c : Acris l), (d n).ρ ((PAlg.base l).cris n c) = Ideal.Quotient.mk _ (L.lam c)) (M : Model l K) (s : ℕ)
set_option maxHeartbeats 1600000
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution [FiniteDimensional ℚ_[l] K] (hM : M.Sm) (U : Cov M.q) (hU : ∀ α, U.d α + m ≤ s) (hs : m ≤ s) {j : ℕ}
    (x : ∀ n, M.Hc false n j) (hx : (chainOf hL M s (qb_le hL M s) (rHof d hc M s)).Comp x)
    (f : Module.Dual K (HdR M.q j) →+ L.B) (hf : (chainOf hL M s (qb_le hL M s) (rHof d hc M s)).Rho x f) (N r : ℕ) (hN : N ≤ s)
    (hfil : ∀ n, x n ∈ B.HcFil (B.schFn M.p) (okToOC l K) false n N j) (φ : Module.Dual K (HdR M.q j))
    (hφ : ∀ h ∈ FilR M.q j (r + 1), φ h = 0) : f φ ∈ pdP L.γB (N - r) := by
  obtain ⟨hlin, e, z, hz, hb⟩ := hf
  obtain ⟨e', -, -, hsep⟩ := cg_lift hL M hM s hs j
  have h1 : ∀ n, redM (QA L M s) (some (N : ℤ)) ((l : L.A) ^ n) j z = 0 := fun n => by
    have h2 : redM (QA L M s) none ((l : L.A) ^ n) j z = (l : L.A) ^ e • rHof d hc M s n j (x n) := hz n
    rw [← toSome_redM, h2, map_smul]
    have h3 : toSome (QA L M s) N ((l : L.A) ^ n) j (rHof d hc M s n j (x n)) = 0 :=
      red_fil (d n) M.p s {⊤} ((PAlg.base l).cris n) L.lam (hc n) N j (x n) (hfil n)
    rw [h3, smul_zero]
  have h4 := hsep N (by exact_mod_cast hN) z h1
  rw [← map_smul] at h4
  have h5 := quoM_bMap hL M s (qb_le hL M s) N j _ h4
  haveI := (m_fin M hM j).1
  let bs := Module.finBasis K (HdR M.q j)
  have h6 : (l : L.B) ^ e • ∑ t, f (bs.coord t) • muB L.γB M.q 1 s {⊤} j (bs t) = bMap M s hL (qb_le hL M s) j z := hb bs
  rw [LinearMap.map_smulₛₗ, ← h6, map_pow, map_natCast, map_smul, map_smul] at h5
  have hu := unit_B hL
  rw [(hu.pow e').smul_eq_zero, (hu.pow e).smul_eq_zero] at h5
  have h7 := (basisB L.γB s m (pdP_B_bot hL) hs M.q U hU {⊤} sSup_singleton j bs).2 N hN _ h5 r φ hφ
  have h8 : f φ = ∑ t, f (bs.coord t) * algebraMap K L.B (φ (bs t)) := by
    conv_lhs => rw [← bs.dualBasis.sum_repr φ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine (hlin _ _).trans ?_
    rw [Module.Basis.dualBasis_repr, Module.Basis.coe_dualBasis, mul_comm]
    rfl
  rw [h8]
  exact h7
end CrystallineSemistableComparison.Pb.Kap
