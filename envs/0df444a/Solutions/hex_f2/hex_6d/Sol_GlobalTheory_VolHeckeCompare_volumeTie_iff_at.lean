-- Prove2me | solution 1 for GlobalTheory.VolHeckeCompare.volumeTie_iff_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:45:10.51365+00:00
-- url     : https://prove2.me/submissions/379d5209-0cf0-40e9-ae7a-b70a21e8f3b2

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_0d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_UnitaryVolumePairs
import Definitions.hex_42.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroupStatement
import Definitions.hex_26.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariantStatement
import Definitions.hex_e6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsHyperbolicCompletionStatement
import Definitions.hex_8e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FinrankAddTwoMulOfHyperbolicPairsStatement
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticExtNormFormOverAlgebraStatement
import Definitions.hex_61.hex_35.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOneStatement
import Definitions.hex_02.hex_51.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIdeleNotMulNormStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsInfEmbUnique
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Theorems.hex_f5.hex_5f.Thm_GlobalTheory_VolHeckeCompare_isVolPair_iff
import Theorems.hex_0a.hex_24.Thm_GlobalTheory_VolHeckeCompare_isFundamentalDomain_of_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.VolHeckeCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.VolHeckeCompare
theorem _root_.solution (D : D7) :
    (∀ W : HSp D, W.SigOK → (∃ s, ∀ τ, W.sig τ = s) → VolTieAt D W) ↔ UnitaryVolumePairs.VolumeTie D := by
  constructor
  · intro h V P Q hk
    obtain ⟨⟨μ, hμ⟩, h1⟩ := h V hk.1 ⟨_, hk.2⟩
    obtain ⟨⟨𝓕, h𝓕⟩, -⟩ := h1 μ hμ
    refine ⟨⟨μ, 𝓕, (isVolPair_iff hk μ 𝓕).1 ⟨hμ, h𝓕⟩⟩, fun μ' 𝓕' h' => ?_⟩
    obtain ⟨h2, h3⟩ := (isVolPair_iff hk μ' 𝓕').2 h'
    exact (h1 μ' h2).2 𝓕' h3
  · rintro h V hV ⟨⟨P, Q⟩, hs⟩
    have hk : UnitaryVolumePairs.IsOfKind V P Q := ⟨hV, hs⟩
    obtain ⟨⟨μ, 𝓕, h0⟩, h1⟩ := h V P Q hk
    obtain ⟨h2, h3⟩ := (isVolPair_iff hk μ 𝓕).2 h0
    exact ⟨⟨μ, h2⟩, fun μ' h' => ⟨⟨𝓕, isFundamentalDomain_of_haar V h2.1 h'.1 h3⟩,
      fun 𝓕' h4 => h1 μ' 𝓕' ((isVolPair_iff hk μ' 𝓕').1 ⟨h', h4⟩)⟩⟩
end GlobalTheory.VolHeckeCompare
