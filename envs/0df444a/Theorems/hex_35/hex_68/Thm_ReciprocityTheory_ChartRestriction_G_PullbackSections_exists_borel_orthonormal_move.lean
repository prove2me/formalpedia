-- Prove2me | Theorems.hex_35.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_exists_borel_orthonormal_move
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.exists_borel_orthonormal_move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:37:45.18774+00:00
-- url     : https://prove2.me/theorems/35683d5b-b4fd-516f-bb4f-a397d1725ccd
-- title:
--   Pullback Sections: exists borel orthonormal move
-- statement:
--   The Pullback Sections construction uses the exists borel orthonormal move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ExistsBorelOrthonormalMove.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/ExistsBorelOrthonormalMove.lean#L36-L50

import Definitions.hex_81.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_LemmaN
import Definitions.hex_f4.hex_9e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaValCAlpha
import Definitions.hex_72.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ProdCastLESucc
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_b2.hex_cd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExistsBorelOrthonormalMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open NumberField Complex ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {r : ℕ} (X : ReciprocityTheory.ChartRestriction.G.FD.Data E r)

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.exists_borel_orthonormal_move {x : Frame X.Ψ r} (hx : x ∈ X.dom) :
    ∃ b ∈ Bor X.Ψ r, rmul x b ∈ X.dom ∧ X.IsOrtho (rmul x b) := by sorry
