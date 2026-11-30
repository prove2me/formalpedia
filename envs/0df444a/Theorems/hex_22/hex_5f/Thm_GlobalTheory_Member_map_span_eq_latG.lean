-- Prove2me | Theorems.hex_22.hex_5f.Thm_GlobalTheory_Member_map_span_eq_latG
-- name    : GlobalTheory.Member.map_span_eq_latG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:51:35.532198+00:00
-- url     : https://prove2.me/theorems/225f7c7d-e8cd-5bf4-bfa1-7691247b1415
-- title:
--   Member: map span eq lat G
-- statement:
--   The Member construction uses the map span eq lat G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLatticeEmbeddingLiftDatumHermitianSpace.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/ExistsLatticeEmbeddingLiftDatumHermitianSpace.lean#L19-L29

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_a1.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletionStatement
import Definitions.hex_46.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LiftDatumAlternatingFormSignEqOneStatement
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeEmbeddingLiftDatumHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open scoped TensorProduct Matrix Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Member
open GlobalTheory GlobalTheory.Member

theorem GlobalTheory.Member.map_span_eq_latG (D : D7) (V : HSp D) :
    (Submodule.span (𝓞 D.host.E) {v | ∃ a : D.host.E, a ∈ D.host.AA ∧ ∃ x ∈ V.L0, v = a • x}).map
      ((V.frame.equivFun : V.V →ₗ[D.host.E] (Fin V.rank → D.host.E)).restrictScalars (𝓞 D.host.E)) = latG V 1 := by sorry
