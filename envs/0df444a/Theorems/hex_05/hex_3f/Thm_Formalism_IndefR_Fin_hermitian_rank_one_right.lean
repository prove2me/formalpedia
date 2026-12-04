-- Prove2me | Theorems.hex_05.hex_3f.Thm_Formalism_IndefR_Fin_hermitian_rank_one_right
-- name    : Formalism.IndefR.Fin.hermitian_rank_one_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:02:30.902832+00:00
-- url     : https://prove2.me/theorems/053f116b-2a45-56e6-abfb-be7f9b4decf3
-- title:
--   Fin: hermitian rank one right
-- statement:
--   The Fin construction uses the hermitian rank one right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PairingRankOneMemInverseDifferent.lean#L44-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PairingRankOneMemInverseDifferent.lean#L44-L74

import Definitions.hex_f8.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatMod
import Definitions.hex_e7.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharDual
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_2f.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PairingRankOneMemInverseDifferent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}

theorem Formalism.IndefR.Fin.hermitian_rank_one_right (S T : HSp D) (X : Matrix (Fin T.rank) (Fin S.rank) D.host.E) (c' : D.host.E)
    (s' : Fin S.rank → D.host.E) (t' : Fin T.rank → D.host.E) :
    hE S T X (rk1 S T c' s' t') = star c' * ∑ cc, ∑ d, star (t' cc) * T.gram cc d * ∑ a, X d a * s' a := by sorry
