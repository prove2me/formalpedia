-- Prove2me | Theorems.hex_2b.hex_e3.Thm_GlobalTheory_GeomConn_isPreconnected_points
-- name    : GlobalTheory.GeomConn.isPreconnected_points
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:55:12.961996+00:00
-- url     : https://prove2.me/theorems/2be36294-d509-53c1-ae9e-7b3b6f835abe
-- title:
--   Geom Conn: is Preconnected points
-- statement:
--   The Geom Conn construction uses the is Preconnected points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LinearDisjointAlgebraicClosure.lean#L59-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/LinearDisjointAlgebraicClosure.lean#L59-L78

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteImageOfLocallyConstantOnHolomorphicFamilie
import Definitions.hex_9a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsFiniteExtGeomIntegralLocalization
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_06.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LinearDisjointAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeomConn
open scoped TensorProduct IntermediateField
open Topology Filter

theorem GlobalTheory.GeomConn.isPreconnected_points {K A : Type} [Field K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [Algebra K ℂ] [IsDomain (ℂ ⊗[K] A)] :
    IsPreconnected {x : A → ℂ | ∃ φ : A →ₐ[K] ℂ, ⇑φ = x} := by sorry
