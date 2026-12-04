-- Prove2me | Theorems.hex_00.hex_b7.Thm_PositivityTheory_NCmp_mem_conjSrc_iff
-- name    : PositivityTheory.NCmp.mem_conjSrc_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:50.398274+00:00
-- url     : https://prove2.me/theorems/00b702c3-6605-50c3-a833-9db1fc386d96
-- title:
--   NCmp: mem conj Src iff
-- statement:
--   The NCmp construction uses the mem conj Src iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/ConjPl.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SatakeConjugation/ConjPl.lean#L14-L21

import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_CoreStatements_SatakeConjugation_SatFlipLoc
import Definitions.hex_70.hex_78.Def_Formalism_LocalToGlobal_PlaceMapInjectivity_MapPlInjective
import Definitions.hex_d5.hex_bc.Def_Development_WeilBound_CoreStatements_SatakeConjugation_ConjPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open PositivityTheory PositivityTheory.NCmp
open GlobalTheory.CuspRep
variable {L : Type} [Field L] [NumberField L] [IsCMField L]

theorem PositivityTheory.NCmp.mem_conjSrc_iff (v : HeightOneSpectrum (𝓞 L)) (x : 𝓞 L) :
    x ∈ (conjSrc (cc L) v).asIdeal ↔ IsCMField.ringOfIntegersComplexConj L x ∈ v.asIdeal := by sorry
