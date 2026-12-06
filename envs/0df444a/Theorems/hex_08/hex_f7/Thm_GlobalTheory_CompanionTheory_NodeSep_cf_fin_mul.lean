-- Prove2me | Theorems.hex_08.hex_f7.Thm_GlobalTheory_CompanionTheory_NodeSep_cf_fin_mul
-- name    : GlobalTheory.CompanionTheory.NodeSep.cf_fin_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:26:50.037897+00:00
-- url     : https://prove2.me/theorems/08f7332b-6c08-57f7-b0fa-ab59c8fa10bd
-- title:
--   Node Sep: cf fin mul
-- statement:
--   The Node Sep construction uses the cf fin mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean#L147-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmVecTranslate.lean#L147-L149

import Mathlib
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_f0.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSatTw
import Definitions.hex_b0.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMap
import Definitions.hex_4c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemRangeOfKer
import Definitions.hex_ab.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmVecTranslate
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open GlobalTheory.CompanionTheory.NodeSep PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NodeSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}

theorem GlobalTheory.CompanionTheory.NodeSep.cf_fin_mul (k : Kinf E (r + s)) (a b : GL (Fin (r + s)) (Af E)) :
    cf (r + s) k (a * b) = finGL E (r + s) a * cf (r + s) k b := by sorry
