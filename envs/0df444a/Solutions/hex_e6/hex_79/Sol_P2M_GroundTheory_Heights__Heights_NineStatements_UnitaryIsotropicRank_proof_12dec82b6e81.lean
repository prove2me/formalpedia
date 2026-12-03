-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_UnitaryIsotropicRank_proof_12dec82b6e81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T00:44:34.435157+00:00
-- url     : https://prove2.me/submissions/a7f38db7-fada-4f86-9154-fd6e95815102

import Mathlib
import Definitions.hex_bf.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsMore
import Definitions.hex_8f.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PIsotropicRank
import Definitions.hex_3e.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ImportsAlt
import Theorems.hex_9e.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_IsotropicRank_proof_32246cb95dd6
import Theorems.hex_20.hex_76.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ShortIsotropic_proof_491d760f3cfa
import Theorems.hex_76.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NineStatements_ULogBound_proof_de64449d1f00


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open NumberField
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace UnitaryIsotropicRank
theorem _root_.solution : UnitaryIsotropicRank.Statement := by
  intro Em _ _ _ Ψ _ N j A I hI ρ v hv
  obtain ⟨-, hvI, hli, -⟩ := hv
  have hliE : LinearIndependent Em v := (LinearIndependent.iff_fractionRing (𝓞 Em) Em).mp hli
  have hS : ∀ x ∈ (I : Set (Fin N → Em)), ∀ y ∈ (I : Set (Fin N → Em)), hermForm Em A.H x y = 0 := hI
  have hle : Submodule.span Em (Set.range v) ≤ Submodule.span Em (I : Set (Fin N → Em)) :=
    Submodule.span_mono (Set.range_subset_iff.2 hvI)
  calc ρ = Module.finrank Em (Submodule.span Em (Set.range v)) := by
        rw [finrank_span_eq_card hliE, Fintype.card_fin]
    _ ≤ Module.finrank Em (Submodule.span Em (I : Set (Fin N → Em))) := Submodule.finrank_mono hle
    _ ≤ N - j := IsotropicRank.proof Em Ψ N j A (I : Set (Fin N → Em)) hS
end UnitaryIsotropicRank
end GroundTheory.Heights₂.Heights.NineStatements
