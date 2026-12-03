-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_smallSectionCount_le_shift_23dd0953578b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:45:42.241599+00:00
-- url     : https://prove2.me/submissions/60e348ea-6004-42fd-a490-c75ae019ee20

import Mathlib
import Definitions.hex_5c.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountLower
import Definitions.hex_6c.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefCountAlongMultiples
import Definitions.hex_50.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsNefSmallSectionEventually
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
import Definitions.hex_b8.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsCoordNeZero
import Definitions.hex_82.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PNefCountLower
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_d0.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_proof_67bb824a797b
import Theorems.hex_6b.hex_de.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaSpan_proof_17d7ea460ced
import Theorems.hex_9c.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_mul_5ca90682f1b6
import Theorems.hex_bd.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_one_of_isSmallH_8761e8466b59
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets
theorem _root_.solution {y : (Σ k, ι k) → Ω} {A : HermLine ι} {m d : ℕ} {t : Ω}
    (ht : t ∈ chartLat y A.a d) (ht0 : t ≠ 0) (hts : IsSmallH (mCoordIdeal y) y A d t)
    (hfin : {s : chartLat y A.a (m + d) | IsSmallH (mCoordIdeal y) y A (m + d) (s : Ω)}.Finite) :
    smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) m ≤
      smallSectionCount (IsSmallH (mCoordIdeal y) y A) (chartLat y A.a) (m + d) := by
  unfold smallSectionCount
  have : Finite {s : chartLat y A.a (m + d) // IsSmallH (mCoordIdeal y) y A (m + d) (s : Ω)} :=
    hfin.to_subtype
  have hmap : ∀ s : {s : chartLat y A.a m // IsSmallH (mCoordIdeal y) y A m (s : Ω)},
      (s.1 : Ω) * t ∈ chartLat y A.a (m + d) ∧ IsSmallH (mCoordIdeal y) y A (m + d) ((s.1 : Ω) * t) := by
    intro s
    refine ⟨chartLat_mul s.1.2 ht, fun dg dh g h z hg hh hdeg he hz => ?_⟩
    have := SectionBoundedMul.proof K ι Ω y A m d 1 1 _ t s.1.2 ht (isBoundedH_one_of_isSmallH s.2)
      (isBoundedH_one_of_isSmallH hts) dg dh g h z hg hh hdeg he hz
    simpa only [one_mul] using this
  have hcard : Nat.card {s : chartLat y A.a m // IsSmallH (mCoordIdeal y) y A m (s : Ω)} ≤
      Nat.card {s : chartLat y A.a (m + d) // IsSmallH (mCoordIdeal y) y A (m + d) (s : Ω)} :=
    Nat.card_le_card_of_injective (fun s => ⟨⟨(s.1 : Ω) * t, (hmap s).1⟩, (hmap s).2⟩) fun s s' h => by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext (Subtype.ext (mul_right_cancel₀ ht0 h))
  rcases Nat.eq_zero_or_pos (Nat.card {s : chartLat y A.a m // IsSmallH (mCoordIdeal y) y A m (s : Ω)})
    with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hcard)
end GroundTheory.Heights₂.Heights.Targets
