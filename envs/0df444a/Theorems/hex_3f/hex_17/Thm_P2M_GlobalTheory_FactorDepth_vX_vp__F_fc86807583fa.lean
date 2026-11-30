-- Prove2me | Theorems.hex_3f.hex_17.Thm_P2M_GlobalTheory_FactorDepth_vX_vp__F_fc86807583fa
-- name    : P2M_GlobalTheory_FactorDepth_vX_vp__F_fc86807583fa
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:09:12.043377+00:00
-- url     : https://prove2.me/theorems/3f17e610-874d-5dde-90e7-8e93b948a0b4
-- title:
--   P2 M Global Theory Factor Depth v X vp  F fc86807583fa: P2 M Global Theory Factor Depth v X vp  F fc86807583fa
-- statement:
--   The P2 M Global Theory Factor Depth v X vp  F fc86807583fa construction uses the P2 M Global Theory Factor Depth v X vp  F fc86807583fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean#L110-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NonemptyValExtOfOverLa.lean#L110-L118

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_FormalGroupLawLogarithm
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_45.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartLocalDepthLeOfValuedExtensionBound
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_47.hex_03.Def_Formalism_LocalToGlobal_ProjectiveLattices_SatLeaves
import Definitions.hex_31.hex_45.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfB
import Definitions.hex_23.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_TowerOfAt
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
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
open GlobalTheory GlobalTheory.FactorDepth
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.LawLog
variable {T : CDVR} {p : ℕ} [Fact p.Prime] (X : ValExt T p)

theorem P2M_GlobalTheory_FactorDepth_vX_vp__F_fc86807583fa {x : T.Fr} (hx : x ≠ 0) :
    vX_vp X (X.ιF x) = (((vV T.V x : ℝ) / (vV T.V (p : T.Fr) : ℝ) : ℝ) : WithTop ℝ) := by sorry

alias «GlobalTheory».«FactorDepth».«vX_vp_ιF» := P2M_GlobalTheory_FactorDepth_vX_vp__F_fc86807583fa
