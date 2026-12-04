-- Prove2me | Theorems.hex_25.hex_aa.Thm_GlobalTheory_AdjDatumMove_red_actO
-- name    : GlobalTheory.AdjDatumMove.red_actO
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T14:03:13.511391+00:00
-- url     : https://prove2.me/theorems/25aae4b6-b1cf-5fc4-8e4d-f051b241be38
-- title:
--   Adj Datum Move: red act O
-- statement:
--   The Adj Datum Move construction uses the red act O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L269-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdjointHalfDatumStabilizerPairMove.lean#L269-L281

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {D : D7}

theorem GlobalTheory.AdjDatumMove.red_actO (S T : HSp D) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D))
    {g : GA D S} {h : GA D T} (hg : finE S g ∈ St βS) (hh : finE T h ∈ St βT) {x : WO S T}
    (hx : IsIntM (frMapAdj S T βS βT x)) :
    IsIntM (frMapAdj S T βS βT (actO S T g h x)) ∧ ∀ PP : Pl D.host.E,
      redM PP (frMapAdj S T βS βT (actO S T g h x)) =
        (redFn βS PP (finE S g)).val * redM PP (frMapAdj S T βS βT x) * ((redFn βT PP (finE T h))⁻¹).val := by sorry
