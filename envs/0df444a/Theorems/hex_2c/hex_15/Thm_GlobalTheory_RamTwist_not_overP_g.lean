-- Prove2me | Theorems.hex_2c.hex_15.Thm_GlobalTheory_RamTwist_not_overP_g
-- name    : GlobalTheory.RamTwist.not_overP_g
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:50:37.397278+00:00
-- url     : https://prove2.me/theorems/2c15492a-389e-5969-bcbe-cc754bf39146
-- title:
--   Ram Twist: not over P g
-- statement:
--   The Ram Twist construction uses the not over P g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareMuDivChiRamifiedAtTwistPlace.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareMuDivChiRamifiedAtTwistPlace.lean#L21-L33

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_0a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAbovePlaceOfTrivialUnits
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_1d.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedAtPlaceIdempotentOfHeckeCharUnramifi
import Definitions.hex_73.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareMuDivChiRamifiedAtTwistPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.SqTop
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamTwist

theorem GlobalTheory.RamTwist.not_overP_g {D : D7} {T : Type} {Lc : LevCh D T} {sc : Consts} (G : GridData Lc sc)
    {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∉ G.pl.S0) (PP : HeightOneSpectrum (𝓞 D.host.E))
    (hPP : PP.under (𝓞 D.host.F) = v) (k : Fin 2) : ¬ Formalism.L2.Host.OverP D.host (D.host.g k) PP := by sorry
