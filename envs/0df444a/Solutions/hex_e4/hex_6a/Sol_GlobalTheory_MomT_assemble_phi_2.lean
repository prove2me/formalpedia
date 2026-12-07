-- Prove2me | solution 2 for GlobalTheory.MomT.assemble_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:13.594665+00:00
-- url     : https://prove2.me/submissions/94e94dce-70fc-4d13-adcc-57d001c98e3c

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ce.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFacts
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotDivLatMulLatHomAt
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Definitions.hex_c5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSum
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepsSupOfFiniteQuot
import Definitions.hex_f3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFacts
import Definitions.hex_33.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSplitPlace
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_c5.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RatIntOfIsIntegral
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousToZModComp
import Definitions.hex_74.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NegOneZpowRound
import Definitions.hex_58.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentCompanion
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_65.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexPerDvd
import Definitions.hex_ab.hex_91.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ApplyMemLocP
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Definitions.hex_b6.hex_10.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemSuppBarOfNe
import Theorems.hex_66.hex_2f.Thm_GlobalTheory_MomT_assemble
import Theorems.hex_e4.hex_25.Thm_GlobalTheory_MomT_phiT_add
import Theorems.hex_c4.hex_44.Thm_GlobalTheory_MomT_ker_of_mulLat
import Theorems.hex_86.hex_30.Thm_GlobalTheory_MomT_homAt_mono
import Theorems.hex_f3.hex_87.Thm_GlobalTheory_MomT_norm_phiT_le
import Theorems.hex_8b.hex_2e.Thm_GlobalTheory_MomT_mem_suppBar_of_ne
import Theorems.hex_7c.hex_b1.Thm_GlobalTheory_MomT_Ctx_sub
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_49.hex_b1.Thm_GlobalTheory_MomPlace_places
import Theorems.hex_38.hex_0c.Thm_GlobalTheory_MomT_CosetSum_lat
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.MomT
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable
variable {X : Fields} {A : Amb X} {a b : ℕ} {S SG SG₁ SG₂ : Finset (HeightOneSpectrum (𝓞 X.E))} {ϖ : 𝓞 X.E} {p g cA : ℕ}
  [Fact p.Prime] {lam : TaylorLogMetric.Qbar →+* ℂ_[p]} {ι : X.K →+* ℂ_[p]} {un : X.Tau → ℂ_[p]} {w : HeightOneSpectrum (𝓞 X.K)}
namespace GlobalTheory.MomT
theorem _root_.solution (h : Ctx A a b S SG ϖ p g cA) (hlam : ∀ k, A.σ₀ k ∈ TaylorLogMetric.Qbar ∧ TaylorLogMetric.lamC lam (A.σ₀ k) = ι k)
    (hw : Induces ι w) (d : DecoSet X.E a (divs ϖ) SG₁) (d' : DecoSet X.E b (divs ϖ) SG₂)
    (hχ : A.chiF a b d.1.N d'.1.N ∈ TaylorLogMetric.Qbar) (hχ1 : ‖TaylorLogMetric.lamC lam (A.chiF a b d.1.N d'.1.N)‖ = 1)
    (Ξ₀ : HomE X.E a b → X.K) (hΞ : OffDatum cA (p * g) d.1.N d'.1.N SG w Ξ₀)
    (C : AddSubgroup (HomE X.E a b)) (hC : ∀ y ∈ C, y ∈ homAt S d.1.N d'.1.N ∧ y ∈ mulLat (p * g) (homAt SG d.1.N d'.1.N) ∧
      ∀ P : ↥(divs ϖ), ∀ v ∈ d.1.at P.1, y v ∈ d'.1.at P.1 ∧ d'.1.f P (y v) = 0)
    (J : Finset (HomE X.E a b)) (hJ : IsReps (mulLat (p * g) (homAt S d.1.N d'.1.N)).toAddSubgroup C J)
    (Sup : Set (HomE X.E a b)) (tab : HomE X.E a b → (DVar X.Tau a b →₀ ℕ) → ℂ_[p])
    (h3 : ∀ x ∈ divLat cA (homAt S d.1.N d'.1.N), x ∈ suppBar d.1 d'.1 → InIntClosure Sup tab Set.univ
      fun m => TaylorLogMetric.lamC lam (∑ j ∈ J, jetC A.cD (A.thInd S d.1.N d'.1.N (p * g) (x + j)) m)) :
    InIntClosure Sup tab (RatIdx A S cA (p * g) d.1.N d'.1.N fun x => phiT X.K d.1 d'.1 x * Ξ₀ x)
      fun m => ι (jetSum A S cA (p * g) d.1.N d'.1.N (fun x => phiT X.K d.1 d'.1 x * Ξ₀ x) m) := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sub
  have hd : ∀ x ∈ divLat cA (homAt S d.1.N d'.1.N), x ∈ divLat cA (homAt SG d.1.N d'.1.N) :=
    fun x hx => homAt_mono s2 _ _ hx
  refine assemble A S d.1.N d'.1.N lam ι hlam cA (p * g) s4 s5 ⟨d.2.lat, d.2.uni⟩ ⟨d'.2.lat, d'.2.uni⟩ _ hχ hχ1 C
    (fun y hy => Submodule.smul_mem (homAt S d.1.N d'.1.N) (cA : 𝓞 X.E) (hC y hy).1) J hJ (fun x hx y hy => ?_)
    (fun x hx y hy => ?_) (fun x hx => ?_) Sup tab fun x hx h0 => h3 x hx (mem_suppBar_of_ne (left_ne_zero_of_mul h0))
  · rw [phiT_add X.K d'.2 x (ker_of_mulLat d'.2 s1 (fun P hP => ?_) hy),
      (hΞ x (hd x hx)).2 y (Submodule.map_mono (homAt_mono s2 _ _) hy)]
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (s3 P hP)
  · rw [phiT_add X.K d'.2 x (hC y hy).2.2, (hΞ x (hd x hx)).2 y (hC y hy).2.1]
  · rw [map_mul, norm_mul]
    exact mul_le_one₀ (norm_phiT_le ι _ _ x) (norm_nonneg _)
      ((_root_.GlobalTheory.MomPlace.places X.K p A.σ₀ ι).2.1 w hw _ (hΞ x (hd x hx)).1)
end GlobalTheory.MomT
