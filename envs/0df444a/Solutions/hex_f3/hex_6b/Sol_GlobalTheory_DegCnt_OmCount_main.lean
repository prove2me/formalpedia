-- Prove2me | solution 1 for GlobalTheory.DegCnt.OmCount.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:41.444898+00:00
-- url     : https://prove2.me/submissions/6faf27a2-4be3-4ffc-a978-2c6ea0860761

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_72.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsStarStableIdealAbsorbingMinorsStatement
import Definitions.hex_97.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardLatticesNearReferenceLatticeLeStatement
import Definitions.hex_51.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardSublatticesDefiniteQuotientNormalFormLeStatement
import Definitions.hex_eb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeOfLatMod
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_53.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardUnimodularHermGluingsLeStatement
import Definitions.hex_64.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummaryStatement
import Definitions.hex_15.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonUnipotentStabiliserPreservesTermsAndDatumStatement
import Definitions.hex_4a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitiveStatement
import Definitions.hex_f1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagPairDefiniteThetaLatticeLeFixedIndexBoundStatement
import Definitions.hex_95.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairExistsUnipotentSplitLatticeStatement
import Definitions.hex_ff.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormExistsConjNearReferenceStatement
import Definitions.hex_72.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexNeZero
import Definitions.hex_c9.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitTermWeightLeNearReferenceLatticeStatement
import Definitions.hex_3d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairOmSumSameDatumLe
import Theorems.hex_a8.hex_13.Thm_GlobalTheory_DegCnt_OmCount_encard_le_of_fibres
import Theorems.hex_0d.hex_93.Thm_GlobalTheory_DegCnt_OmCount_tsum_orbits_le
import Theorems.hex_48.hex_b7.Thm_GlobalTheory_DegCnt_OmCount_numeric
import Theorems.hex_15.hex_c5.Thm_GlobalTheory_DegCnt_OmCount_om_smul
import Theorems.hex_98.hex_06.Thm_GlobalTheory_DegCnt_OmCount_isLatMod_latLa
import Theorems.hex_cf.hex_4b.Thm_GlobalTheory_DegCnt_OmCount_inf_Wt_of_split
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_DegCnt_OmCount_idx_dual_le
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c0.hex_32.Thm_GlobalTheory_T_card_sublattices_definiteQuotient_normalForm_le
import Theorems.hex_34.hex_f2.Thm_GlobalTheory_T_commonUnipotent_stabiliser_preserves_terms_and_datum
import Theorems.hex_1d.hex_c6.Thm_GlobalTheory_T_encard_lattices_near_reference_lattice_le
import Theorems.hex_30.hex_da.Thm_GlobalTheory_T_encard_unimodular_hermGluings_le
import Theorems.hex_61.hex_4c.Thm_GlobalTheory_T_exists_star_stable_ideal_absorbing_minors
import Theorems.hex_8c.hex_27.Thm_GlobalTheory_T_flagPairDefiniteThetaLattice_le_fixed_index_bound
import Theorems.hex_2a.hex_da.Thm_GlobalTheory_T_hermFramePairNormalForm_exists_conj_near_reference
import Theorems.hex_04.hex_d7.Thm_GlobalTheory_T_hermFramePairNormalForm_geometry_summary
import Theorems.hex_ce.hex_06.Thm_GlobalTheory_T_hermFramePair_exists_unipotent_split_lattice
import Theorems.hex_c2.hex_d1.Thm_GlobalTheory_T_splitTermWeight_le_near_referenceLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.OmCount
namespace GlobalTheory.DegCnt.OmCount
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ) (N : NF H r), ∀ (g : ℕ) (Λ : Submodule (𝓞 K) V), 1 ≤ g → N.IsTerm g Λ → ∀ i b : ℕ, N.omSum (fun Λ' => N.IsTerm g Λ' ∧ N.SameDat g Λ Λ' ∧ N.iI g Λ' = i ∧ N.bI Λ' = b) ≤ ENNReal.ofReal (((i : ℝ) * b) ^ Module.finrank K N.Wt * (i : ℝ) ^ cf K * (N.Db * N.Del * N.NT) ^ (10000 * (r + 1) ^ 3)) := by
  intro K V _ _ _ _ _ _ _ _ H hK r N g Λ hg hΛ i b
  obtain ⟨𝔠, hcn, hDb, hDel, hQ⟩ := GlobalTheory.T.exists_star_stable_ideal_absorbing_minors K V H hK r N g Λ hg hΛ
  refine hQ _ fun c0 c1 c2 c3 => ?_
  obtain ⟨-, -, hcompl, hrk, -, -, -, -, -, hT, -⟩ := GlobalTheory.T.hermFramePairNormalForm_geometry_summary K V H hK r N
  have hrkPi : Module.finrank K (perp H N.Wt) = 2 * r + 1 := by
    have := Submodule.finrank_add_eq_of_isCompl hcompl
    unfold NF.Pi at this
    omega
  have hNT : 1 ≤ N.NT := one_le_pow₀ (by exact_mod_cast hT)
  set S : Set (Submodule (𝓞 K) V) := {Λ' | (N.IsTerm g Λ' ∧ N.SameDat g Λ Λ' ∧ N.iI g Λ' = i ∧ N.bI Λ' = b) ∧
    N.Split Λ' ∧ N.Near (𝔠 ^ (12 * r + 50)) Λ'} with hS
  set B : ℝ := (b : ℝ) ^ Module.finrank K N.Wt * N.Del ^ r *
    (Ideal.absNorm 𝔠 : ℝ) ^ (2 * (3 * (12 * r + 50) + 11) * (2 * r + 1) ^ 2) with hB
  have hQs : ∀ Λ', (N.IsTerm g Λ' ∧ N.SameDat g Λ Λ' ∧ N.iI g Λ' = i ∧ N.bI Λ' = b) → ∀ s ∈ N.R,
      (N.IsTerm g (s • Λ') ∧ N.SameDat g Λ (s • Λ') ∧ N.iI g (s • Λ') = i ∧ N.bI (s • Λ') = b) := by
    rintro Λ' ⟨h1, h2, h3, h4⟩ s hs
    obtain ⟨k1, k2, k3, k4⟩ := GlobalTheory.T.commonUnipotent_stabiliser_preserves_terms_and_datum K V H hK r N g Λ' hg h1 s hs
    refine ⟨k1, ⟨k2.1.trans h2.1, k2.2.1.trans h2.2.1, k2.2.2.trans h2.2.2⟩, ?_, k4.trans h4⟩
    rw [← h3]
    unfold NF.iI latLa
    rw [k3, k2.2.2]
  have step1 : N.omSum (fun Λ' => N.IsTerm g Λ' ∧ N.SameDat g Λ Λ' ∧ N.iI g Λ' = i ∧ N.bI Λ' = b) ≤
      ((S.encard : ℕ∞) : ℝ≥0∞) * ENNReal.ofReal B := by
    refine tsum_orbits_le (G := N.R)
      (fun Λ' => N.IsTerm g Λ' ∧ N.SameDat g Λ Λ' ∧ N.iI g Λ' = i ∧ N.bI Λ' = b) (fun Λ' => ENNReal.ofReal (N.om Λ')) S _ ?_
    intro Λ' h
    obtain ⟨s, hs, hsp⟩ := GlobalTheory.T.hermFramePair_exists_unipotent_split_lattice K V H hK r N g Λ' hg h.1
    have h' := hQs Λ' h s hs
    obtain ⟨t, ht, hsp', hnear⟩ := GlobalTheory.T.hermFramePairNormalForm_exists_conj_near_reference K V H hK r N g _ hg h'.1 𝔠 c0 c1 c2 c3 hsp
    have h'' := hQs _ h' t ht.1
    refine ⟨ENNReal.ofReal_le_ofReal ?_, ⟨t, ht.1⟩ * ⟨s, hs⟩, ?_⟩
    · rw [← om_smul hK N hg h.1 hs, ← om_smul hK N hg h'.1 ht.1, hB, ← h''.2.2.2]
      exact GlobalTheory.T.splitTermWeight_le_near_referenceLattice K V H hK r N g _ hg h''.1 𝔠 c0 c1 c2 c3 _ hsp' hnear
    · rw [mul_smul]
      exact ⟨h'', hsp', hnear⟩
  refine step1.trans ?_
  rcases Set.eq_empty_or_nonempty S with hE | ⟨Λ₀, hΛ₀⟩
  · rw [hE]; simp
  have hi : 1 ≤ i := by
    rw [← hΛ₀.1.2.2.1]
    exact (GlobalTheory.T.flagPairDefiniteThetaLattice_le_fixed_index_bound K V H hK r N g Λ₀ hg hΛ₀.1.1).2.2.1
  have hTh := GlobalTheory.T.card_sublattices_definiteQuotient_normalForm_le K V H hK r N _ i hi (isLatMod_latLa hK N hg hΛ)
  have hP := GlobalTheory.T.encard_lattices_near_reference_lattice_le K V H hK r N (𝔠 ^ (12 * r + 50)) (pow_ne_zero _ c0)
  have step2 := encard_le_of_fibres S
    ({Th : Submodule (𝓞 K) V | rs (𝓞 K) (II N.F N.F') ≤ Th ∧ Th ≤ latLa N.F N.F' Λ (g : 𝓞 K) ∧
        idx (latLa N.F N.F' Λ (g : 𝓞 K)) Th = i} ×ˢ
      {P : Submodule (𝓞 K) V | 𝔠 ^ (12 * r + 50) • N.P0 ≤ P ∧ 𝔠 ^ (12 * r + 50) • P ≤ N.P0})
    (fun Λ' => (latTh N.F N.F' Λ', Λ' ⊓ rs (𝓞 K) N.Pi))
    (ENNReal.ofReal (((N.Del * N.NT) ^ 2) ^ (2 * r + 1))) ?_ ?_
  rotate_left
  · rintro Λ' ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    have e : latLa N.F N.F' Λ' (g : 𝓞 K) = latLa N.F N.F' Λ (g : 𝓞 K) := by
      unfold latLa; rw [h2.2.2]
    refine ⟨⟨?_, ?_, ?_⟩, h6⟩
    · show _ ≤ latTh N.F N.F' Λ'
      rw [h5]; exact le_sup_right
    · rw [← e]; exact (GlobalTheory.T.flagPairDefiniteThetaLattice_le_fixed_index_bound K V H hK r N g Λ' hg h1).1
    · rw [← e]; exact h3
  · rintro Λ' ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩
    have hgl := GlobalTheory.T.encard_unimodular_hermGluings_le K V H hK N.Wt (Λ' ⊓ rs (𝓞 K) N.Wt) (Λ' ⊓ rs (𝓞 K) N.Pi) _ hcompl rfl
    refine le_trans (ENat.toENNReal_le.2 (Set.encard_le_encard ?_)) (hgl.trans ?_)
    · rintro Λ'' ⟨⟨⟨k1, -⟩, k5, -⟩, k⟩
      refine ⟨k1.1.1, ?_, (Prod.ext_iff.1 k).2⟩
      rw [inf_Wt_of_split hK N k5, inf_Wt_of_split hK N h5]
      exact congrArg (· ⊓ rs (𝓞 K) N.Wt) (Prod.ext_iff.1 k).1
    · rw [hrkPi, ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast]
      gcongr
      exact idx_dual_le hK N hg h1 h5
  rw [Set.encard_prod, ENat.toENNReal_mul] at step2
  have hipos : (0 : ℝ) < i := by exact_mod_cast hi
  have hDel0 : 0 ≤ N.Del := by linarith
  have hP' : (Ideal.absNorm (𝔠 ^ (12 * r + 50)) : ℝ≥0∞) ^ (2 * (2 * r + 1) ^ 2) =
      ENNReal.ofReal (((Ideal.absNorm 𝔠 : ℝ) ^ (12 * r + 50)) ^ (2 * (2 * r + 1) ^ 2)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, map_pow,
      Nat.cast_pow]
  rw [hP'] at hP
  refine le_trans (mul_le_mul_left (step2.trans (mul_le_mul_left (mul_le_mul' hTh hP) _)) _) ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (numeric r _ i b (cf K) _ N.Db N.Del N.NT _ hipos (by positivity) (by positivity)
    (by positivity) hDb hDel hNT hcn le_rfl)
end GlobalTheory.DegCnt.OmCount
