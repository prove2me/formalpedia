-- Prove2me | Theorems.hex_0e.hex_20.Thm_PositivityTheory_Rg_Cz_J_conj_sum_coord
-- name    : PositivityTheory.Rg.Cz.J.conj_sum_coord
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:35:51.437748+00:00
-- url     : https://prove2.me/theorems/0e204d9a-58d1-516c-9bdb-f4cc42c7f0d6
-- title:
--   J: conj sum coord
-- statement:
--   The J construction uses the conj sum coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/UnitaryTwistCoordinates/UnitTw.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/UnitaryTwistCoordinates/UnitTw.lean#L19-L26

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_29.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalisedCuspFormL2Bounded
import Definitions.hex_99.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionSkewAdjointL2
import Definitions.hex_59.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantHermitianForm
import Definitions.hex_90.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AuxiliaryCuspLemma
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_14.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisRepresentationAdmitted
import Definitions.hex_8a.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotIsTemperedGLDetRepTwo_09eadfe22f830d76
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_db.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_UnitaryTwistCoordinates_UnitTw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.GKCoh MeasureTheory PositivityTheory.S2.Clozel
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J

theorem PositivityTheory.Rg.Cz.J.conj_sum_coord {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] (z : Cinf E) :
    starRingEnd ℂ (∑ τ : E →+* ℂ, coord τ z) = ∑ τ : E →+* ℂ, coord τ z := by sorry
