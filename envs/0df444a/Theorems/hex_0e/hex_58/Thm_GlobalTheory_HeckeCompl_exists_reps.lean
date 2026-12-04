-- Prove2me | Theorems.hex_0e.hex_58.Thm_GlobalTheory_HeckeCompl_exists_reps
-- name    : GlobalTheory.HeckeCompl.exists_reps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:13:02.739573+00:00
-- url     : https://prove2.me/theorems/0e58d396-1009-5fe3-856a-4dd6a51944e8
-- title:
--   Hecke Compl: exists reps
-- statement:
--   The Hecke Compl construction uses the exists reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralHeckeElementExists.lean#L169-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralHeckeElementExists.lean#L169-L195

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralHeckeElementExists
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_SplitPlace_exists_reps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.HeckeCompl
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt LamHat)
open Formalism.IndefR.Bridge (IsDC)
open scoped Matrix
variable {D : D7} {V : HSp D}
variable {P : HeightOneSpectrum (𝓞 D.host.E)} {e : Formalism.L2.Theta.AE D}

theorem GlobalTheory.HeckeCompl.exists_reps {G : Type} [Group G] {J S : Subgroup G} {K : Set G} {T : G → Prop} (hS : ∀ g, g ∈ S ↔ T g)
    (hK : ∀ g, T g → (g ∈ J ↔ g ∈ K)) (hs : ∀ k ∈ J, ∃ a ∈ J, ∃ b ∈ J, T a ∧ (∀ x ∈ S, Commute x b) ∧ k = a * b)
    (hθ : ∃ θ : G → G, (∀ g, T g → T (θ g)) ∧ (∀ x y, T x → T y → θ (x * y) = θ y * θ x) ∧ (∀ x, T x → θ (θ x) = x) ∧
      (∀ k ∈ {k | k ∈ K ∧ T k}, θ k ∈ K) ∧ ∀ g, T g → ∃ a ∈ {k | k ∈ K ∧ T k}, ∃ b ∈ {k | k ∈ K ∧ T k}, θ g = a * g * b)
    (hrep : ∀ g, T g → ∃ R : Finset G, (∀ γ ∈ R, T γ) ∧
      (∀ γ ∈ R, ∃ k₁ ∈ {k | k ∈ K ∧ T k}, ∃ k₂ ∈ {k | k ∈ K ∧ T k}, γ = k₁ * g * k₂) ∧
      ∀ x : G, (∃ k₁ ∈ {k | k ∈ K ∧ T k}, ∃ k₂ ∈ {k | k ∈ K ∧ T k}, x = k₁ * g * k₂) →
        ∃! γ, γ ∈ R ∧ γ⁻¹ * x ∈ {k | k ∈ K ∧ T k})
    {α : G} (hα : T α) : ∃ R R' : Finset G, IsDC J α⁻¹ R ∧ IsDC J α R' ∧ R.card = R'.card := by sorry
