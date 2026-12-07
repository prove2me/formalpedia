-- Prove2me | Theorems.hex_05.hex_26.Thm_GlobalTheory_CompanionTheory_WeilCount_lattice_sum
-- name    : GlobalTheory.CompanionTheory.WeilCount.lattice_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:54:00.190102+00:00
-- url     : https://prove2.me/theorems/05262bed-7953-5a1b-b05c-1913c4482038
-- title:
--   Weil Count: lattice sum
-- statement:
--   The Weil Count construction uses the lattice sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaRapidDecaySiegelSet.lean#L23-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaRapidDecaySiegelSet.lean#L23-L121

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_22.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumDecayBoundStatement
import Definitions.hex_79.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerCoordinatesBoundStatement
import Definitions.hex_d0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicDenominatorStatement
import Definitions.hex_eb.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InversePointTorusScalingStatement
import Definitions.hex_1c.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRapidDecaySiegelSet
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilCount
open NumberField IsDedekindDomain Matrix

theorem GlobalTheory.CompanionTheory.WeilCount.lattice_sum {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {I : Type} [Fintype I] (τ : I → (E →+* ℂ)) (hτ : Function.Surjective fun i => InfinitePlace.mk (τ i))
    {n : ℕ} {ι : Type} [Fintype ι] (R : Matrix ι (Fin n) E) (R' : Matrix (Fin n) ι E) (hR : R' * R = 1)
    (L : Set (Matrix (Fin n) (Fin 1) (Af F ⊗[F] E))) (hL : IsCompact L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (s : ι → ℝ), (∀ i, 0 < s i) → ∀ (U : Matrix (Fin n) (Fin 1) E → ℝ), (∀ ξ, 0 ≤ U ξ) →
      (∀ ξ, ξ.map (fun x => (1 : Af F) ⊗ₜ[F] x) ∈ L → ∀ ρ i, ‖τ ρ ((R * ξ) i 0)‖ ≤ s i * U ξ) →
      ∀ N, 2 * (Fintype.card ι * Module.finrank ℚ E) ≤ N →
      ∑' ξ : Matrix (Fin n) (Fin 1) E, ENNReal.ofReal (((1 + U ξ) ^ N)⁻¹ *
          Set.indicator L (fun _ => (1 : ℝ)) (ξ.map (fun x => (1 : Af F) ⊗ₜ[F] x))) ≤
        ENNReal.ofReal (∏ i, (1 + K * s i) ^ Module.finrank ℚ E) := by sorry
