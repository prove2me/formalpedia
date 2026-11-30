-- Prove2me | Theorems.hex_22.hex_55.Thm_P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_isCanonicalFrom_ea1c12b8e0c0
-- name    : P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_isCanonicalFrom_ea1c12b8e0c0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:31:32.978459+00:00
-- url     : https://prove2.me/theorems/2255cfce-4560-5c51-8ab1-9c9fbe924065
-- title:
--   P2 M Ground Theory Heights  Heights Canonical Filtration exists is Canonical From ea1c12b8e0c0: P2 M Ground Theory Heights  Heights Canonical Filtration exists is Canonical From ea1c12b8e0c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Canonical Filtration exists is Canonical From ea1c12b8e0c0 construction uses the P2 M Ground Theory Heights  Heights Canonical Filtration exists is Canonical From ea1c12b8e0c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L401-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Slopes/PCanonicalFiltration.lean#L401-L413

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

theorem P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_isCanonicalFrom_ea1c12b8e0c0 (hfin : DegreeBoundedFinite.Statement) (hsub : DegreeSupInf.Statement)
    (F : Submodule (𝓞 K) E.carrier) :
    E.Saturated F → ∃ (m : ℕ) (f : Fin (m + 1) → Submodule (𝓞 K) E.carrier), IsCanonicalFrom E F f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CanonicalFiltration».«exists_isCanonicalFrom» := P2M_GroundTheory_Heights__Heights_CanonicalFiltration_exists_isCanonicalFrom_ea1c12b8e0c0
