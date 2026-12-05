-- Prove2me | Theorems.hex_46.hex_8f.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_UnitA_compFin_inclR
-- name    : PositivityTheory.SiegelWeilFormula.Ldexb.UnitA.compFin_inclR
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:00:05.823956+00:00
-- url     : https://prove2.me/theorems/468fe5cb-f231-5c16-a92d-058660727280
-- title:
--   Unit A: comp Fin incl R
-- statement:
--   The Unit A construction uses the comp Fin incl R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/ExistsLocUnit.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LocalUnitExistence/ExistsLocUnit.lean#L52-L54

import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_c5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationAlgebraMapEqOfInertPlace
import Definitions.hex_0a.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_ExistsLocUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb PositivityTheory.SiegelWeilFormula.Ldexb.UnitA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField E]

theorem PositivityTheory.SiegelWeilFormula.Ldexb.UnitA.compFin_inclR (v : Pl F) (x : E) : compFin F E v (inclR (AF F) x) = inclR (Fv F v) x := by sorry
