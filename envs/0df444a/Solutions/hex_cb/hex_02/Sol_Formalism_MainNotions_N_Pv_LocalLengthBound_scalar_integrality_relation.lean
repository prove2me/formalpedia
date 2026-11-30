-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.scalar_integrality_relation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:03:10.353861+00:00
-- url     : https://prove2.me/submissions/b80c6e34-f9be-4a7d-acd2-ee5f1021a9c6

import Mathlib
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_ExistsXPowMul
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_ff.hex_67.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLevEq
import Definitions.hex_a4.hex_21.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_JumpsLetExists
import Definitions.hex_72.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_SmulSDivMem
import Definitions.hex_1e.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_GammaLevelsExpansion
import Definitions.hex_4c.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_QpEqUnit
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_H2Bound
import Definitions.hex_b1.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentMemInvariantsLetter
import Theorems.hex_23.hex_04.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_prime_natCast_ne_zero
import Theorems.hex_68.hex_d0.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_q_pow_component_ne_zero
import Theorems.hex_1e.hex_00.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_level_qParameter_eq_X_mul_unit
import Theorems.hex_2b.hex_41.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_q_pow_dvd_of_level_vanishing
import Theorems.hex_37.hex_26.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_sub_alt
import Theorems.hex_80.hex_06.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_smul_alt
import Theorems.hex_65.hex_46.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_mul_alt
import Theorems.hex_5e.hex_ff.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_qP
import Theorems.hex_d2.hex_0d.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_pow_alt
import Theorems.hex_58.hex_63.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_idempotent_mul
import Theorems.hex_2f.hex_67.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_exists_qExpansion
import Theorems.hex_12.hex_08.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_unique
import Theorems.hex_33.hex_b6.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_pk_mem_invariants
import Theorems.hex_a9.hex_10.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_qExpansion_pk_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_af.hex_aa.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_le
import Theorems.hex_a0.hex_a9.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PChain_trans
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6e.hex_d8.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_cancel_comp
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_f6.hex_82.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR_qP_A__01e9dc1c5a58
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries Formalism.MainNotions.WachCoordinates
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
variable {W : LocWach PD LL O v n}
variable [IsDomain O] [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution [IsDiscreteValuationRing O] [IsFractionRing O LL] (hC2 : Formalism.MainNotions.CrystallineLiftingInputs.PowerSeriesDVRFactorisation)
    (hR : Formalism.MainNotions.UnusedSlot80.ToolsR.RingP W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hpu : ¬ IsUnit ((PD.p : ℕ) : O))
    (hinj : Function.Injective (algebraMap O LL)) (a : ZMod n) (ζ : LL) (hζ : IsPrimitiveRoot ζ PD.p)
    (y b η : ℕ) (hb : 1 ≤ b) (hby : (b : ℝ) / (PD.p : ℝ) ≤ (y : ℝ))
    (α : LetA O n) (hα : α ∈ W.AΔ) (θ : LL)
    (hrel : ∀ R < b + η, coeff R (W.lev a ζ α) =
      θ * coeff R (W.lev a ζ (Formalism.MainNotions.LiftingTheory.pk W 1 ^ y * qP W ^ η))) :
    ∃ o : O, algebraMap O LL o = (PD.p : LL) ^ h2cp PD.p y b * θ := by
  haveI : Fact PD.p.Prime := ⟨PD.hp⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hϖL : algebraMap O LL ϖ ≠ 0 := by
    intro h; exact hϖ0 (hinj (by rw [h, map_zero]))
  obtain ⟨eO, ⟨μ, hμ⟩⟩ := IsDiscreteValuationRing.associated_pow_irreducible (prime_natCast_ne_zero W) hϖ
  have heO : 1 ≤ eO := by
    rcases Nat.eq_zero_or_pos eO with h | h
    · exfalso; apply hpu
      rw [h, pow_zero] at hμ
      exact ⟨⟨_, _, hμ, by rw [mul_comm]; exact hμ⟩, rfl⟩
    · exact h

  by_cases hθ : ∃ o : O, algebraMap O LL o = θ
  · obtain ⟨o, ho⟩ := hθ
    exact ⟨((PD.p : ℕ) : O) ^ h2cp PD.p y b * o, by rw [map_mul, map_pow, map_natCast, ho]⟩
  obtain ⟨x, z, hz, hxz⟩ := IsFractionRing.div_surjective (A := O) θ
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz
  have hzL : algebraMap O LL z ≠ 0 := by intro h; exact hz0 (hinj (by rw [h, map_zero]))
  have hx0 : x ≠ 0 := by
    rintro rfl; apply hθ; exact ⟨0, by rw [map_zero, ← hxz, map_zero, zero_div]⟩
  obtain ⟨m, ⟨ux, hux⟩⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hϖ
  obtain ⟨k, ⟨uz, huz⟩⟩ := IsDiscreteValuationRing.associated_pow_irreducible hz0 hϖ
  have hθz : θ * algebraMap O LL z = algebraMap O LL x := by rw [← hxz, div_mul_cancel₀ _ hzL]

  have hθ2 : θ * algebraMap O LL (ϖ ^ k) * algebraMap O LL (ux : O) =
      algebraMap O LL (ϖ ^ m) * algebraMap O LL (uz : O) := by
    rw [← huz, ← hux, map_mul, map_mul, ← hθz]; ring
  have hmk : m < k := by
    by_contra hle
    push_neg at hle
    apply hθ
    refine ⟨ϖ ^ (m - k) * (uz : O) * ((ux⁻¹ : Oˣ) : O), ?_⟩
    have hk : algebraMap O LL (ϖ ^ k) * algebraMap O LL (ux : O) ≠ 0 := by
      rw [← map_mul]; intro h
      exact mul_ne_zero (pow_ne_zero _ hϖ0) ux.ne_zero (hinj (by rw [h, map_zero]))
    apply mul_right_cancel₀ hk
    rw [← mul_assoc θ, hθ2]
    have hpow : ϖ ^ m = ϖ ^ (m - k) * ϖ ^ k := by rw [← pow_add, Nat.sub_add_cancel hle]
    simp only [← map_mul]
    rw [hpow]
    congr 1
    have hu : ((ux⁻¹ : Oˣ) : O) * ux = 1 := Units.inv_mul ux
    linear_combination (ϖ ^ (m - k) * uz * ϖ ^ k) * hu
  set t := k - m with ht
  set ε : Oˣ := uz * ux⁻¹ with hε
  have hθt : θ * algebraMap O LL (ϖ ^ t) = algebraMap O LL (ε : O) := by
    have hmL : algebraMap O LL (ϖ ^ m) * algebraMap O LL (ux : O) ≠ 0 := by
      rw [← map_mul]; intro h
      exact mul_ne_zero (pow_ne_zero _ hϖ0) ux.ne_zero (hinj (by rw [h, map_zero]))
    apply mul_right_cancel₀ hmL
    have hk : ϖ ^ k = ϖ ^ t * ϖ ^ m := by rw [← pow_add, ht, Nat.sub_add_cancel hmk.le]
    calc θ * algebraMap O LL (ϖ ^ t) * (algebraMap O LL (ϖ ^ m) * algebraMap O LL (ux : O))
        = θ * algebraMap O LL (ϖ ^ k) * algebraMap O LL (ux : O) := by rw [hk, map_mul]; ring
      _ = algebraMap O LL (ϖ ^ m) * algebraMap O LL (uz : O) := hθ2
      _ = _ := by
          rw [hε, Units.val_mul, map_mul]
          have : algebraMap O LL ((ux⁻¹ : Oˣ) : O) * algebraMap O LL (ux : O) = 1 := by
            rw [← map_mul, Units.inv_mul, map_one]
          linear_combination (-(algebraMap O LL (ϖ ^ m) * algebraMap O LL (uz : O))) * this

  obtain ⟨S, -, hS⟩ := level_qParameter_eq_X_mul_unit hR hA a ζ hζ
  have hPi : W.lev a ζ (Formalism.MainNotions.LiftingTheory.pk W 1 ^ y * qP W ^ η) =
      X ^ η * (W.lev a ζ (Formalism.MainNotions.LiftingTheory.pk W 1) ^ y * S ^ η) := by
    rw [map_mul, map_pow, map_pow, hS]; ring
  have hα0 : ∀ j < η, coeff j (W.lev a ζ α) = 0 := by
    intro j hj
    rw [hrel j (by omega), hPi, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  obtain ⟨α', hα'm, hα'⟩ := q_pow_dvd_of_level_vanishing hR hA hpu hinj a ζ hζ η α hα hα0

  have hPm : Formalism.MainNotions.LiftingTheory.pk W 1 ^ y * qP W ^ η ∈ W.AΔ :=
    W.AΔ.mul_mem (W.AΔ.pow_mem (pk_mem_invariants hR) y) (W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.ToolsR.qP_AΔ hR) η)
  set β := (ϖ ^ t) • α - (ε : O) • (Formalism.MainNotions.LiftingTheory.pk W 1 ^ y * qP W ^ η) with hβ
  have hβm : β ∈ W.AΔ := W.AΔ.sub_mem (W.AΔ.smul_mem hα _) (W.AΔ.smul_mem hPm _)
  have hβ0 : ∀ j < b + η, coeff j (W.lev a ζ β) = 0 := by
    intro j hj
    rw [hβ, map_sub, map_smul, map_smul, map_sub, coeff_smul, coeff_smul, hrel j hj,
      Algebra.smul_def, Algebra.smul_def, ← hθt]
    ring
  obtain ⟨h₁, hh₁m, hh₁⟩ := q_pow_dvd_of_level_vanishing hR hA hpu hinj a ζ hζ (b + η) β hβm hβ0

  have hcan : qP W ^ η * ((ϖ ^ t) • α' - (ε : O) • ((letE a : LetA O n) * Formalism.MainNotions.LiftingTheory.pk W 1 ^ y)) =
      qP W ^ η * (qP W ^ b * h₁) := by
    have e1 : (letE a : LetA O n) * β = (ϖ ^ t) • ((letE a : LetA O n) * α) -
        (ε : O) • ((letE a : LetA O n) * (Formalism.MainNotions.LiftingTheory.pk W 1 ^ y * qP W ^ η)) := by
      rw [hβ, mul_sub, mul_smul_comm, mul_smul_comm]
    rw [hh₁, hα'] at e1
    simp only [Algebra.smul_def] at e1 ⊢
    linear_combination -e1
  have hrel2 := Formalism.MainNotions.UnusedSlot80.ToolsR.cancel_comp (q_pow_component_ne_zero hR η) hcan

  obtain ⟨ε', u', hε', hu', hFp⟩ := qExpansion_pk_one hR hpu hA hinj a ζ hζ
  obtain ⟨Fα, hFα⟩ := exists_qExpansion hR hpu a α' hα'm
  obtain ⟨Fh, hFh⟩ := exists_qExpansion hR hpu a h₁ hh₁m
  have hL := qExpansion_sub_alt (qExpansion_smul_alt (ϖ ^ t) hFα)
    (qExpansion_smul_alt (ε : O) (qExpansion_idempotent_mul (qExpansion_pow_alt hR hFp y)))
  have hR2 := qExpansion_mul_alt hR (qExpansion_pow_alt hR (qExpansion_qP hR a) b) hFh
  rw [hrel2] at hL
  have hEq := qExpansion_unique hR hA hinj a ζ hζ hL hR2
  set Fp := C ((PD.p : ℕ) : O) * ε' + u' * X ^ PD.p
  have hmem : Fp ^ y ∈ Ideal.span {C (ϖ ^ t), (X : PowerSeries O) ^ b} := by
    rw [Ideal.mem_span_pair]
    refine ⟨C ((ε⁻¹ : Oˣ) : O) * Fα, -(C ((ε⁻¹ : Oˣ) : O) * Fh), ?_⟩
    have hu : C ((ε⁻¹ : Oˣ) : O) * C (ε : O) = (1 : PowerSeries O) := by
      rw [← map_mul, Units.inv_mul, map_one]
    simp only [smul_eq_C_mul] at hEq
    linear_combination (C ((ε⁻¹ : Oˣ) : O)) * hEq + Fp ^ y * hu
  have hc2 := hC2 O PD.p ϖ eO hϖ heO ⟨μ, hμ⟩ ε' u' hε' hu' b y t hb hby hmem

  have hcp : (t : ℝ) ≤ (eO : ℝ) * (h2cp PD.p y b : ℝ) := by
    have heO' : (0 : ℝ) < eO := by exact_mod_cast heO
    have h1 : (t : ℝ) ≤ (h2cp PD.p y b : ℝ) * (eO : ℝ) := (div_le_iff₀ heO').mp (hc2.trans (Nat.le_ceil _))
    linarith [mul_comm (h2cp PD.p y b : ℝ) (eO : ℝ)]
  have htc : t ≤ eO * h2cp PD.p y b := by exact_mod_cast hcp

  refine ⟨((μ⁻¹ : Oˣ) : O) ^ h2cp PD.p y b * (ε : O) * ϖ ^ (eO * h2cp PD.p y b - t), ?_⟩
  have htL : algebraMap O LL (ϖ ^ t) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hϖL
  apply mul_right_cancel₀ htL
  have hl : ((PD.p : ℕ) : O) = ϖ ^ eO * ((μ⁻¹ : Oˣ) : O) := by
    rw [← hμ, mul_assoc, Units.mul_inv, mul_one]
  calc algebraMap O LL (((μ⁻¹ : Oˣ) : O) ^ h2cp PD.p y b * (ε : O) * ϖ ^ (eO * h2cp PD.p y b - t)) *
        algebraMap O LL (ϖ ^ t)
      = algebraMap O LL (((PD.p : ℕ) : O) ^ h2cp PD.p y b * (ε : O)) := by
        rw [← map_mul, hl, mul_pow, ← pow_mul]
        congr 1
        have : ϖ ^ (eO * h2cp PD.p y b) = ϖ ^ (eO * h2cp PD.p y b - t) * ϖ ^ t := by
          rw [← pow_add, Nat.sub_add_cancel htc]
        rw [this]; ring
    _ = (PD.p : LL) ^ h2cp PD.p y b * θ * algebraMap O LL (ϖ ^ t) := by
        rw [map_mul, map_pow, map_natCast, ← hθt]; ring
end Formalism.MainNotions.N.Pv.LocalLengthBound
