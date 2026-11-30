-- Prove2me | Theorems.hex_3d.hex_79.Thm_CrystallineSemistableComparison_AdicGeo_isSum_geom
-- name    : CrystallineSemistableComparison.AdicGeo.isSum_geom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:24:06.650121+00:00
-- url     : https://prove2.me/theorems/3d79e79f-b0ff-4c06-9d3f-1f43fe566753
-- title:
--   Adic Geo: is Sum geom
-- statement:
--   The Adic Geo construction uses the is Sum geom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L54-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdicTorsionCup/PrimOfOver.lean#L54-L58

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem CrystallineSemistableComparison.AdicGeo.isSum_geom {M : Model l K} {r : ℕ} {P : Fin r → Model l K} (u : ∀ a, (P a).X ⟶ M.X)
    (hu : ∀ a, u a ≫ M.p = (P a).p) (h : IsSum u) :
    IsSum (fun a => GlobalTheory.Et.geomMap (PadicAlgCl l) (P a).q (Model.genMap (u a) (hu a)) (Model.genMap_q (u a) (hu a))) := by sorry
