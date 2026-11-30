-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT.inv_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:51:51.384741+00:00
-- url     : https://prove2.me/submissions/00754375-5ae9-4fb9-b576-dc88624b942f

import Definitions.hex_e5.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExpRules
import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_79.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingHypothesesOfCrystalline
import Theorems.hex_a5.hex_2b.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl__pow_aa4cda1a37c4
import Theorems.hex_87.hex_47.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_dl_smulO
import Theorems.hex_61.hex_e7.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT__pow_mem_pullJ_2e7ec2514949
import Theorems.hex_66.hex_da.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evaluation_add
import Theorems.hex_49.hex_68.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_mul
import Theorems.hex_ea.hex_ea.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_C
import Theorems.hex_75.hex_65.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_evalZero_sum
import Theorems.hex_0b.hex_56.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avA_mem
import Theorems.hex_72.hex_f2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_inv
import Theorems.hex_4c.hex_9d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_smul
import Theorems.hex_35.hex_f7.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_add
import Theorems.hex_31.hex_68.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_smul__8ef7e8633d5c
import Theorems.hex_1d.hex_dc.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_of_inv
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_mem_pullJ
import Theorems.hex_70.hex_8f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_smulO_eq
import Theorems.hex_62.hex_4e.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_avD_sum
import Theorems.hex_a5.hex_20.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_frobeniusPoly_eq_evalZero
import Theorems.hex_c6.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_f_mem
import Theorems.hex_6b.hex_26.Thm_Formalism_MainNotions_RamifiedCoefficientChains_Sh_ZT_idempotent_mul_eq_eval_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d2.hex_ac.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_PStep_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1a.hex_55.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_unit
import Theorems.hex_78.hex_7d.Thm_Formalism_MainNotions_WachCoordinates_Br_letE_mul_self
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
noncomputable section
open Classical
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.Sh Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open Formalism.MainNotions.CrystallineLiftingInputs (DL InPN pullJ fMX TCase IsTrunc InI IsSer IsRem eY PolesFin TTool2 THor)
open Formalism.MainNotions.LiftingTheory (qp pk CaseA)
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable {W} {T : LocLat G Qp LL O}
namespace Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
theorem _root_.solution [IsDomain O] (hR9 : R9 W T) (hΔ : IsUnit ((W.DelF.card : ℕ) : O)) {i : ZMod n} {j X σ r : ℕ}
    {e : Fin r → W.DD T} (z : Fin r → W.DD T) (Z : Matrix (Fin r) (Fin r) (PowerSeries O))
    (hU : ∀ x ∈ pullJ W T i j, DL W T (i + (j : ZMod n)) x →
      ∃! a : Fin r → PowerSeries O, x = ∑ k, at0 W (a k) • ((W.φD T) ^ j) (e k))
    (he1 : ∀ k, e k ∈ W.N T ∧ DL W T i (e k)) (hzD : ∀ k, DL W T (i + (j : ZMod n)) (z k))
    (hzZ : ∀ k, z k = ∑ m, at0 W (Z m k) • ((W.φD T) ^ j) (e m)) (m : Fin r) (a : Fin r → LetA O n)
    (q : W.DD T) (hq : q ∈ pullJ W T i j)
    (heq : ((PD.p : ℕ) : O) ^ (2 * σ) • ((W.φD T) ^ j) (e m) = ∑ k, a k • z k + fMX W 1 X • q) :
    ∃ Zc Pc : Fin r → PowerSeries O, ∀ m', PowerSeries.C (if m' = m then ((PD.p : ℕ) : O) ^ (2 * σ) else 0) =
      ∑ k, Z m' k * Zc k + PowerSeries.X * (PowerSeries.X + ((PD.p : ℕ) : PowerSeries O)) ^ X * Pc m' := by
  set vv : Fin r → W.DD T := fun m => ((W.φD T) ^ j) (e m) with hvv
  set c := i + (j : ZMod n)
  have hvD : ∀ m, DL W T c (vv m) := fun m => dl_φpow W (he1 m).2 j
  have hvJ : ∀ m, vv m ∈ pullJ W T i j := fun m => φpow_mem_pullJ W (he1 m).1 (he1 m).2 j
  set u : O := ↑hΔ.unit⁻¹
  have hu : u * ((W.DelF.card : ℕ) : O) = 1 := by simp [u]
  have h1 : avD W (((PD.p : ℕ) : O) ^ (2 * σ) • vv m) = ((W.DelF.card : ℕ) : O) • (((PD.p : ℕ) : O) ^ (2 * σ) • vv m) :=
    avD_of_inv W (dl_smulO W _ (hvD m)).2
  have h2 : avD W (∑ k, a k • z k) = ∑ k, avA W (a k) • z k := by
    rw [avD_sum]; exact Finset.sum_congr rfl fun k _ => avD_smul W (a k) (hzD k).2
  have h3 : avD W (fMX W 1 X • q) = fMX W 1 X • avD W q := avD_smulΔ W (f_mem hR9 X) q
  have hav : ((W.DelF.card : ℕ) : O) • (((PD.p : ℕ) : O) ^ (2 * σ) • vv m) =
      ∑ k, avA W (a k) • z k + fMX W 1 X • avD W q := by
    rw [← h1, ← h2, ← h3, ← avD_add W]; exact congrArg (avD W) heq
  set w : Fin r → LetA O n := fun k => algebraMap O (LetA O n) u * avA W (a k)
  set q₁ := u • avD W q
  have hav2 : ((PD.p : ℕ) : O) ^ (2 * σ) • vv m = ∑ k, w k • z k + fMX W 1 X • q₁ := by
    have := congrArg (fun x => u • x) hav
    simp only [smul_smul] at this
    rw [← mul_assoc, hu, one_mul] at this
    rw [this, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [smulO_eq, smul_smul]
    · rw [smul_comm]
  set qb := (letE c : LetA O n) • q₁
  have hav3 : ((PD.p : ℕ) : O) ^ (2 * σ) • vv m = ∑ k, w k • z k + fMX W 1 X • qb := by
    have := congrArg (fun x => (letE c : LetA O n) • x) hav2
    simp only [smul_add, Finset.smul_sum] at this
    rw [(dl_smulO W _ (hvD m)).1] at this
    rw [this]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_comm, (hzD k).1]
    · rw [smul_comm]
  have hqbJ : qb ∈ pullJ W T i j :=
    Submodule.smul_mem _ _ (Submodule.smul_of_tower_mem _ _ (avD_mem_pullJ W hq))
  have hqbD : DL W T c qb := by
    refine ⟨by rw [smul_smul, Formalism.MainNotions.WachCoordinates.Br.letE_mul_self], fun δ hδ => ?_⟩
    rw [Formalism.MainNotions.WachCoordinates.Br.γD_smulA, Formalism.MainNotions.WachCoordinates.Br.γA_letE, map_smul, avD_inv W q δ hδ]
  obtain ⟨Pc, hPc⟩ := (hU qb hqbJ hqbD).exists
  have hw : ∀ k, w k ∈ W.AΔ :=
    fun k => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (avA_mem W (a k))
  choose g hg using fun k => idempotent_mul_eq_eval_zero hR9 (hw k) c
  have hterm : ∀ k, w k • z k = at0 W (g k) • z k := by
    intro k
    conv_lhs => rw [← (hzD k).1]
    conv_rhs => rw [← (hzD k).1]
    rw [smul_smul, smul_smul, hg k]
  have hs : ∑ m', (at0 W (PowerSeries.C (if m' = m then ((PD.p : ℕ) : O) ^ (2 * σ) else 0))) • vv m' =
      ((PD.p : ℕ) : O) ^ (2 * σ) • vv m := by
    simp only [evalZero_C]
    rw [Finset.sum_eq_single m (fun m' _ hm => by rw [if_neg hm, map_zero, zero_smul]) (by simp),
      if_pos rfl, algebraMap_smul]
  have hexp : ((PD.p : ℕ) : O) ^ (2 * σ) • vv m = ∑ m', at0 W (∑ k, Z m' k * g k +
      PowerSeries.X * (PowerSeries.X + ((PD.p : ℕ) : PowerSeries O)) ^ X * Pc m') • vv m' := by
    rw [hav3, Finset.sum_congr rfl fun k _ => hterm k, frobeniusPoly_eq_evalZero hR9 X, hPc, Finset.smul_sum]
    simp only [hzZ, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← Finset.sum_smul, ← add_smul]
    congr 1
    rw [evaluation_add W hR9.hz, evalZero_sum W hR9.hz]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [evalZero_mul W hR9.hz, mul_comm]
    · simp only [evalZero_mul W hR9.hz]
  have hxJ : ((PD.p : ℕ) : O) ^ (2 * σ) • vv m ∈ pullJ W T i j := Submodule.smul_of_tower_mem _ _ (hvJ m)
  have huq := (hU _ hxJ (dl_smulO W _ (hvD m))).unique hs.symm hexp
  exact ⟨g, Pc, fun m' => congrFun huq m'⟩
end Formalism.MainNotions.RamifiedCoefficientChains.Sh.ZT
