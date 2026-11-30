-- Prove2me | solution 1 for Formalism.L2.Pj.efW_unimod_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:58.116449+00:00
-- url     : https://prove2.me/submissions/87820e52-7cc3-49f6-9bdf-ad6c7e0512f5

import Definitions.hex_97.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatumOfRecordSignature
import Definitions.hex_c4.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumEmbeddingsEq
import Definitions.hex_16.hex_a1.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatMat
import Definitions.hex_a2.hex_d3.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatTheta
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_9a.hex_49.Thm_Formalism_L2_Pj_efW_unimod_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions ComplexConjugate Matrix Formalism.L2.Pj.DatLin
open scoped TensorProduct
attribute [local instance] Formalism.L2.Pj.instStarDat
attribute [local instance] Classical.propDecidable
attribute [local semireducible] thW

namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (j : ℕ) (hI : DatInt D j) : Function.Bijective (efW D j hI) :=
  efW_unimod_of Formalism.IndefR.Fin.factPrincipalDatum D j hI
end Formalism.L2.Pj
