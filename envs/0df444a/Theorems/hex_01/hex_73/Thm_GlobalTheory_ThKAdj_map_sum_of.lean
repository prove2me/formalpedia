-- Prove2me | Theorems.hex_01.hex_73.Thm_GlobalTheory_ThKAdj_map_sum_of
-- name    : GlobalTheory.ThKAdj.map_sum_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T05:00:33.859504+00:00
-- url     : https://prove2.me/theorems/01737bcf-e6b9-5f12-ab63-45a91bfd825d
-- title:
--   Th KAdj: map sum of
-- statement:
--   The Th KAdj construction uses the map sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleLocalEquivariance.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedTripleLocalEquivariance.lean#L27-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaFinitePlacesStatement
import Definitions.hex_cf.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIntegrabilityStatement
import Definitions.hex_5a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalEquivariance
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThKAdj
open scoped ComplexConjugate
open MeasureTheory
variable {V Y : Type*} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.ThKAdj.map_sum_of (D : Submodule ℂ V) (T : V → Y → ℂ)
    (hT : ∀ Φ ∈ D, ∀ Ψ ∈ D, ∀ c : ℂ, T (Φ + c • Ψ) = T Φ + c • T Ψ) {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (Φ : ι → V) (hΦ : ∀ i ∈ s, Φ i ∈ D) : T (∑ i ∈ s, c i • Φ i) = ∑ i ∈ s, c i • T (Φ i) := by sorry
