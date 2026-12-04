-- Prove2me | Theorems.hex_1d.hex_45.Thm_GroundTheory_Arith_SchemeCoh_exists_pushforward_iso_of_supportedIn
-- name    : GroundTheory.Arith.SchemeCoh.exists_pushforward_iso_of_supportedIn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:51:22.774599+00:00
-- url     : https://prove2.me/theorems/1d4583f1-1932-4445-8e61-8e387c1035a1
-- title:
--   Scheme Coh: exists pushforward iso of supported In
-- statement:
--   The Scheme Coh construction uses the exists pushforward iso of supported In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L204-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L204-L220

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.exists_pushforward_iso_of_supportedIn (F : X.Modules) (hF : IsCoherent F) {T : Set X}
    (hT : IsClosed T) (hFT : Scheme.Modules.SupportedIn F T) :
    ∃ I : X.IdealSheafData, (I.support : Set X) ⊆ T ∧ ∃ G : I.subscheme.Modules, IsCoherent G ∧
      Nonempty ((Scheme.Modules.pushforward I.subschemeι).obj G ≅ F) := by sorry
