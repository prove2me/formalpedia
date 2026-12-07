-- Prove2me | solution 1 for GlobalTheory.JetsFromTables.jetSum_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:23.099426+00:00
-- url     : https://prove2.me/submissions/68598258-bf59-4ce2-8ddc-1b1adb58e7aa

import Mathlib
import Definitions.hex_95.hex_62.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_OffSmall
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_17.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemRatIdxOfJetsRatDeg
import Definitions.hex_9e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetLossOfFamilyFacts
import Definitions.hex_b2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumJetsTranslate
import Definitions.hex_cf.hex_05.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeBadPrimesLevelsHypothesesProofStatement
import Definitions.hex_fb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbeddingStatement
import Definitions.hex_8e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceExtendsToIso
import Definitions.hex_a0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPadicEmbeddingLeOneOfMemInverseHalfDifferent
import Definitions.hex_19.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoeffInLetters
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
import Definitions.hex_58.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedFamilyNonzeroThetaVectorsNumberField
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFinite
import Definitions.hex_0d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotDvdDiscrHost
import Definitions.hex_69.hex_49.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_EntryG
import Definitions.hex_80.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaJetIntegralityTypePrimeOfSplitTableBound
import Theorems.hex_c8.hex_54.Thm_GlobalTheory_JetsFromTables_latSum_coarsen
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f6.hex_78.Thm_GlobalTheory_DatumJets_map_jetSum
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.AtG
open GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound (recFields recPrimes recSeam HostTie AnTie badS)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (jetSum RatIdx)
open GlobalTheory.DatumJets (SplitSet map_jetSum)
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetsFromTables
variable {X : Fields} (A : Amb X) {a b : ℕ} {S : Finset (HeightOneSpectrum (𝓞 X.E))}
  {N : Submodule (𝓞 X.E) (Sp X.E a)} {N' : Submodule (𝓞 X.E) (Sp X.E b)}
namespace GlobalTheory.JetsFromTables
theorem _root_.solution (hLa : A.LaHyp a b S) (hE : A.ESmooth a b) (hN : IsSdLat N) (hN' : IsSdLat N') {cA c₁ c₂ M : ℕ} (hA : 0 < cA)
    (hM : 0 < M) (h₁ : c₁ ∣ M) (h₂ : c₂ ∣ M) (Ξ : HomE X.E a b → X.K)
    (i₁ : ∀ x y, y ∈ mulLat c₁ (homAt S N N') → Ξ (x + y) = Ξ x) (i₂ : ∀ x y, y ∈ mulLat c₂ (homAt S N N') → Ξ (x + y) = Ξ x)
    {m : DVar X.Tau a b →₀ ℕ} (r₁ : m ∈ RatIdx A S cA c₁ N N' Ξ) (r₂ : m ∈ RatIdx A S cA c₂ N N' Ξ) :
    jetSum A S cA c₁ N N' Ξ m = jetSum A S cA c₂ N N' Ξ m := by
  have p₁ := Nat.pos_of_dvd_of_pos h₁ hM
  have p₂ := Nat.pos_of_dvd_of_pos h₂ hM
  obtain ⟨k₁, e₁⟩ := h₁
  obtain ⟨k₂, e₂⟩ := h₂
  apply A.σ₀.injective
  rw [map_jetSum A S hN hN' hA p₁ Ξ r₁, map_jetSum A S hN hN' hA p₂ Ξ r₂,
    ← latSum_coarsen A hLa hE hN hN' hA p₁ (Nat.pos_of_mul_pos_left (e₁ ▸ hM)) _ (fun x y hy => congrArg A.σ₀ (i₁ x y hy)),
    ← latSum_coarsen A hLa hE hN hN' hA p₂ (Nat.pos_of_mul_pos_left (e₂ ▸ hM)) _ (fun x y hy => congrArg A.σ₀ (i₂ x y hy)),
    ← e₁, ← e₂]
end GlobalTheory.JetsFromTables
