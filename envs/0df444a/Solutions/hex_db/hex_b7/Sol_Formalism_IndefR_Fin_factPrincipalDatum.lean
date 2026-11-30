-- Prove2me | solution 1 for Formalism.IndefR.Fin.factPrincipalDatum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:18:51.775225+00:00
-- url     : https://prove2.me/submissions/4cddbc8e-5565-4459-a17c-f86caf76a4da

import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Theorems.hex_96.hex_5c.Thm_Formalism_IndefR_Fin_diffKPrincipal
import Theorems.hex_83.hex_38.Thm_Formalism_IndefR_Fin_ccNorm
import Theorems.hex_64.hex_cd.Thm_Formalism_BasicNotions_factPrincipalDatum_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField FractionalIdeal
open Formalism Formalism.IndefR Formalism.IndefR.Fin
namespace Formalism.IndefR.Fin
theorem _root_.solution : Formalism.BasicNotions.FactPrincipalDatum :=
  Formalism.BasicNotions.factPrincipalDatum_of diffKPrincipal ccNorm
end Formalism.IndefR.Fin
