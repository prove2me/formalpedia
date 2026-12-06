-- Prove2me | solution 1 for GlobalTheory.SWQ.finite_annihilators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:30:38.358975+00:00
-- url     : https://prove2.me/submissions/53238e84-ff66-4834-be98-fb29328664f8

import Mathlib
import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
import Definitions.hex_0a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalComponentsNontrivialAdelicCharacter
import Definitions.hex_2d.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPosNatMemOpenAdeleSubgroup
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_68.hex_e8.Def_GroundTheory_GlobalFields_TateThesis_NoSmallSubgroups
import Definitions.hex_a6.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteAdeleVectorAnnihilatorsCompactOpenBasis
import Theorems.hex_78.hex_1e.Thm_GlobalTheory_SWQ_FinAnnih_annihilator_mem_nhds
import Theorems.hex_55.hex_1d.Thm_GlobalTheory_SWQ_FinAnnih_basis_nhds
import Theorems.hex_cd.hex_0e.Thm_GlobalTheory_SWQ_FinAnnih_isCompact_annihilator
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SWQ
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (ψ : AddChar (AF F) ℂ)
    (lam : InfinitePlace F → ℝ) (ν : Measure (AF F)) (a : Fin N → F), Ctx ψ lam ν a →
    (∀ L : AddSubgroup (Fin N → Af F), IsOpen (L : Set (Fin N → Af F)) →
      IsCompact {u : Fin N → Af F | ∀ y ∈ L, ψ (pairA F 0 (Bd (Af F) a u y)) = 1}) ∧
    (∀ K : Set (Fin N → Af F), IsCompact K →
      {y : Fin N → Af F | ∀ u ∈ K, ψ (pairA F 0 (Bd (Af F) a u y)) = 1} ∈ 𝓝 0) ∧
    ∀ U ∈ 𝓝 (0 : Fin N → Af F), ∃ L : AddSubgroup (Af F), IsOpen (L : Set (Af F)) ∧
      IsCompact (L : Set (Af F)) ∧ ∀ u : Fin N → Af F, (∀ l, u l ∈ L) → u ∈ U := by
  intro F _ _ N ψ lam ν a hC
  obtain ⟨hTR, hψ, -, -, ha⟩ := hC
  haveI : IsTotallyReal F := hTR
  exact ⟨fun L hL => FinAnnih.isCompact_annihilator ψ hψ a ha L hL,
    fun K hK => FinAnnih.annihilator_mem_nhds ψ hψ.1 a K hK,
    fun U hU => FinAnnih.basis_nhds U hU⟩
