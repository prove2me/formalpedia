-- Prove2me | Theorems.hex_0a.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_tail_0af7f3d28230
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_tail_0af7f3d28230
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:31.130735+00:00
-- url     : https://prove2.me/theorems/0ad40bd9-c005-5755-9323-23e324567380
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From tail 0af7f3d28230: P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From tail 0af7f3d28230
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From tail 0af7f3d28230 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration Is Canonical From tail 0af7f3d28230 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L291-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L291-L310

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_tail_0af7f3d28230 {F : Submodule (𝓞 K) E.carrier} {k : ℕ}
    {g : Fin (k + 2) → Submodule (𝓞 K) E.carrier} (hg : IsCanonicalFrom E F g) :
    IsCanonicalFrom E (g 1) (Fin.tail g) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«IsCanonicalFrom».«tail» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_IsCanonicalFrom_tail_0af7f3d28230
