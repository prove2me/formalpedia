-- Prove2me | solution 1 for GlobalTheory.DegCnt.DualPos.lift_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:27:20.37544+00:00
-- url     : https://prove2.me/submissions/0068353c-2a64-4839-957d-c1ff11be0d85

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairIdealKillsDiscriminantModulesStatement
import Definitions.hex_a2.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsLocalizedModuleSubtype
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairSplitTermNearReferenceBySkew
import Theorems.hex_ef.hex_06.Thm_GlobalTheory_DegCnt_DualPos_smul_le_iff
import Theorems.hex_bd.hex_35.Thm_GlobalTheory_HermLat_isLatMod_top_bot_iff
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_HermLat_mem_dual_iff
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_96.hex_63.Thm_GlobalTheory_UnimodQuot_exists_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.DualPos
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
namespace GlobalTheory.DegCnt.DualPos
theorem _root_.solution {H : HermSpace K V} {r : ℕ} (N : NF H r) {Λ : Submodule (𝓞 K) V} (hU : IsUnimod H Λ)
    (hL : IsLift N.F N.F' N.Wt) (hsp : N.Split Λ) {c : Ideal (𝓞 K)}
    (hk : c • dual H (latTh N.F N.F' Λ) ≤ latTh N.F N.F' Λ) {l v : V} (hl : l ∈ Λ) (hv : v ∈ N.Pi)
    (hw : l - v ∈ N.Wt) : v ∈ Bd c Λ := by
  have hΛ := (isLatMod_top_bot_iff Λ).1 hU.1
  have hII : II N.F N.F' ≤ V0 N.F N.F' := inf_le_left.trans (le_sup_left.trans le_sup_left)
  unfold NF.Split at hsp
  rw [hsp] at hk
  have hd : l - v ∈ dual H ((Λ ⊓ rs (𝓞 K) N.Wt) ⊔ rs (𝓞 K) (II N.F N.F')) := by
    rw [mem_dual_iff]
    constructor
    · obtain ⟨s, hs⟩ := GlobalTheory.UnimodQuot.exists_smul_mem hΛ (l - v)
      have hs0 : algebraMap (𝓞 K) K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
      have hs' : algebraMap (𝓞 K) K s • (l - v) ∈ Λ := by rw [algebraMap_smul]; exact hs
      rw [← Submodule.smul_mem_iff _ hs0]
      exact Submodule.subset_span (Submodule.mem_sup_left ⟨hs', N.Wt.smul_mem _ hw⟩)
    · intro x hx
      obtain ⟨a, ⟨ha, haW⟩, i, hi, rfl⟩ := Submodule.mem_sup.1 hx
      have e1 : H.B (l - v) i = 0 := by rw [← H.herm, hL.1 _ hw i (hII hi), star_zero]
      have e2 : H.B v a = 0 := (mem_perp_iff H _ v).1 hv a haW
      rw [map_add, e1, add_zero, map_sub, LinearMap.sub_apply, e2, sub_zero]
      rw [← hU.2] at hl
      exact ((mem_dual_iff H Λ l).1 hl).2 a ha
  intro a ha
  obtain ⟨x, ⟨hx, hxW⟩, i, hi, h⟩ := Submodule.mem_sup.1 (smul_le_iff.1 hk _ hd a ha)
  have hiW : i ∈ N.Wt ⊓ II N.F N.F' := by
    refine ⟨?_, hi⟩
    rw [eq_sub_of_add_eq' h]
    exact (rs (𝓞 K) N.Wt).sub_mem ((rs (𝓞 K) N.Wt).smul_mem a hw) hxW
  rw [hL.2.1, Submodule.mem_bot] at hiW
  rw [hiW, add_zero, smul_sub] at h
  have : a • v = a • l - x := by rw [h]; abel
  rw [this]
  exact Λ.sub_mem (Λ.smul_mem a hl) hx
end GlobalTheory.DegCnt.DualPos
