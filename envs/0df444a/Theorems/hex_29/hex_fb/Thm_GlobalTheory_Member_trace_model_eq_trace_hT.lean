-- Prove2me | Theorems.hex_29.hex_fb.Thm_GlobalTheory_Member_trace_model_eq_trace_hT
-- name    : GlobalTheory.Member.trace_model_eq_trace_hT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:12:41.035543+00:00
-- url     : https://prove2.me/theorems/29fb5761-b7cd-57fb-a444-c8dec0e33dda
-- title:
--   Member: trace model eq trace h T
-- statement:
--   The Member construction uses the trace model eq trace h T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/CoeSelfDualLatticeInFrameCoordinatesEq.lean#L140-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ExistenceOfLattices/CoeSelfDualLatticeInFrameCoordinatesEq.lean#L140-L154

import Mathlib
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Member
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
variable {Dw : Datum H} {l : Level H}

theorem GlobalTheory.Member.trace_model_eq_trace_hT (V : HSp D) {r : ℕ} (hr : V.rank = r) (u v : Fin V.rank → D.host.E) :
    Algebra.trace ℚ D.host.E (-(-D.host.xi0) *
      herm (GlobalTheory.RecDict.gmW V hr) (u ∘ Fin.cast hr.symm) (v ∘ Fin.cast hr.symm)) =
    -Algebra.trace ℚ D.host.E (D.host.xi0 * V.hT (V.frame.equivFun.symm v) (V.frame.equivFun.symm u)) := by sorry
