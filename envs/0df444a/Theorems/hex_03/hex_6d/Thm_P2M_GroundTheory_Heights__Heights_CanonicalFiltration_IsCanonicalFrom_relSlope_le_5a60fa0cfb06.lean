-- Prove2me | Theorems.hex_03.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_relSlope_le_5a60fa0cfb06
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_relSlope_le_5a60fa0cfb06
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:30.751448+00:00
-- url     : https://prove2.me/theorems/036d3bd5-f81d-51c2-8b4e-8818d4e1a1aa
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From rel Slope le 5a60fa0cfb06: P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From rel Slope le 5a60fa0cfb
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From rel Slope le 5a60fa0cfb06 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From rel Slope le 5a60fa0cfb06 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L312-L367
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L312-L367

import Mathlib
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_f0.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_StatementsSupInf
import Definitions.hex_fd.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_Slopes_PCanonicalFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.CanonicalFiltration
variable {K : Type} [Field K] [NumberField K] (E : HermitianBundle.{0} K)

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_relSlope_le_5a60fa0cfb06 (hsub : DegreeSupInf.Statement) {F : Submodule (𝓞 K) E.carrier}
    {k : ℕ} {g : Fin (k + 2) → Submodule (𝓞 K) E.carrier} (hg : IsCanonicalFrom E F g)
    {H : Submodule (𝓞 K) E.carrier} (hFH : F < H) :
    E.relSlope F H ≤ E.relSlope F (g 1) ∧ (E.relSlope F H = E.relSlope F (g 1) → H ≤ g 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«IsCanonicalFrom».«relSlope_le» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_relSlope_le_5a60fa0cfb06
