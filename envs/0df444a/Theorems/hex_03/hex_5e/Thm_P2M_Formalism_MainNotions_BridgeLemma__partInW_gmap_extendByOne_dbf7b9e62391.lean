-- Prove2me | Theorems.hex_03.hex_5e.Thm_P2M_Formalism_MainNotions_BridgeLemma__partInW_gmap_extendByOne_dbf7b9e62391
-- name    : P2M_Formalism_MainNotions_BridgeLemma__partInW_gmap_extendByOne_dbf7b9e62391
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:00:09.564854+00:00
-- url     : https://prove2.me/theorems/035ea140-6e49-5cc2-ab5e-3781ef4712be
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  part In W gmap extend By One dbf7b9e62391: P2 M Formalism Main Notions Bridge Lemma  part In W gmap extend By One dbf7b9e62391
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  part In W gmap extend By One dbf7b9e62391 construction uses the P2 M Formalism Main Notions Bridge Lemma  part In W gmap extend By One dbf7b9e62391 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/GluingMassOfGluingFacts.lean#L56-L62

import Definitions.hex_84.hex_e2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_CardOrbitMulCardStabilizer
import Definitions.hex_7b.hex_a6.Def_Formalism_ThetaLiftIndependence_ThetaOrbitSums_LatLiftIndep
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_16.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfGluingFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem P2M_Formalism_MainNotions_BridgeLemma__partInW_gmap_extendByOne_dbf7b9e62391 (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (𝓛 : Submodule (𝓞 D.host.E) (SumWLine D)) :
    intersectFirstSummand D (gmap (extendByOne D γ) 𝓛) = gmap γ (intersectFirstSummand D 𝓛) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«partInW_gmap_extendByOne» := P2M_Formalism_MainNotions_BridgeLemma__partInW_gmap_extendByOne_dbf7b9e62391
