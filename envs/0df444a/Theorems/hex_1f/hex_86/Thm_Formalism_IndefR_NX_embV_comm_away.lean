-- Prove2me | Theorems.hex_1f.hex_86.Thm_Formalism_IndefR_NX_embV_comm_away
-- name    : Formalism.IndefR.NX.embV_comm_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:10:56.795062+00:00
-- url     : https://prove2.me/theorems/1f86c194-5560-5a1f-9788-908e46ec984b
-- title:
--   NX: emb V comm away
-- statement:
--   The NX construction uses the emb V comm away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L457-L472
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/HkSplit.lean#L457-L472

import Definitions.hex_0e.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HeckeCommuteOfCompatibility
import Definitions.hex_a8.hex_3d.Def_Formalism_LocalToGlobal_HeckeThetaElements_IsHeckeElt
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_72.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_HkSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.NX.embV_comm_away (V : HSp D) {v : HeightOneSpectrum (𝓞 D.host.F)} (s : SplitD D v) (c : GA D V)
    (hc : compV V v c = 1) (y : GL (Fin V.rank) (v.adicCompletion D.host.F)) :
    c * embV V s y = embV V s y * c := by sorry
