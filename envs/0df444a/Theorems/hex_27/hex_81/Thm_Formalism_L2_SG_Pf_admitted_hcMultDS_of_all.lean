-- Prove2me | Theorems.hex_27.hex_81.Thm_Formalism_L2_SG_Pf_admitted_hcMultDS_of_all
-- name    : Formalism.L2.SG.Pf.admitted.hcMultDS_of_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:39:55.196131+00:00
-- url     : https://prove2.me/theorems/2781e3e7-53fb-5545-b78e-93959d0b540e
-- title:
--   admitted: hc Mult DS of all
-- statement:
--   The admitted construction uses the hc Mult DS of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/HcMultDSOfAll.lean#L41-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CasimirReductionTheory/OneParameterDerivatives/AdmissibleCasimirScalars/HcMultDSOfAll.lean#L41-L43

import Definitions.hex_48.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_CompactDerivativesBounded
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_c3.hex_e3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_AdmissibleCasimirScalars_HcMultDSOfAll
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.admitted
open Formalism.MainNotions.S Formalism.REAL Formalism.MainNotions.BridgeCPX
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.L2.SG.Pf.admitted.hcMultDS_of_all (h0 : SmoothVectorsDense) (h1 : CalculusOnSmoothVectors) (h2 : CasimirProperties) (h3 : SchurSymmetricDense) (h4 : CasimirScalarBounded)
    (h5 : CompactDerivativesBounded) (h6 : SmallMotionNeighbourhood) (h7 : FormalDegreeFiniteDim) : HCMultDS := by sorry
