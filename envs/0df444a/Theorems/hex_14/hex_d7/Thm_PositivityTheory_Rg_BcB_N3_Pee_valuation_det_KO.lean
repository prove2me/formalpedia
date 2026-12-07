-- Prove2me | Theorems.hex_14.hex_d7.Thm_PositivityTheory_Rg_BcB_N3_Pee_valuation_det_KO
-- name    : PositivityTheory.Rg.BcB.N3.Pee.valuation_det_KO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:33:32.658146+00:00
-- url     : https://prove2.me/theorems/14d70ba0-2285-59f5-9ff7-7af43a5e2472
-- title:
--   Pee: valuation det KO
-- statement:
--   The Pee construction uses the valuation det KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/ValuationDetKO.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/SphericalEmbeddings/ValuationDetKO.lean#L15-L21

import Definitions.hex_59.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_ExtremeSph
import Definitions.hex_bd.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIntegralFacts
import Definitions.hex_f5.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfFixedLine
import Mathlib
import Definitions.hex_5c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducibleSubquotient
import Definitions.hex_af.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_ValuationDetKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pee
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.Rg.BcB.N3.Pee.valuation_det_KO {m : Type} [Fintype m] [DecidableEq m] {g : GL m k} (hg : g ∈ KO k m) :
    valuation k ((GeneralLinearGroup.det g : kˣ) : k) = 1 := by sorry
