-- Prove2me | Theorems.hex_38.hex_c3.Thm_P2M_Formalism_L2_SG_Pf_Vanish2_rv_smul__86be5520494e
-- name    : P2M_Formalism_L2_SG_Pf_Vanish2_rv_smul__86be5520494e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:05:40.977776+00:00
-- url     : https://prove2.me/theorems/38c3b220-e832-5167-b563-1cdb4b501b98
-- title:
--   P2 M Formalism L2 SG Pf Vanish2 rv smul  86be5520494e: P2 M Formalism L2 SG Pf Vanish2 rv smul  86be5520494e
-- statement:
--   The P2 M Formalism L2 SG Pf Vanish2 rv smul  86be5520494e construction uses the P2 M Formalism L2 SG Pf Vanish2 rv smul  86be5520494e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NilradicalLatticeZMemSpan.lean#L124-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NilradicalLatticeZMemSpan.lean#L124-L131

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (I : AutInst)

theorem P2M_Formalism_L2_SG_Pf_Vanish2_rv_smul__86be5520494e (v : InfinitePlace I.F) (c : I.E) (x : Fin I.n → I.E) :
    rvHom I v (c • x) = I.φ v c • rvHom I v x := by sorry

alias «Formalism».«L2».«SG».«Pf».«Vanish2».«rv_smul'» := P2M_Formalism_L2_SG_Pf_Vanish2_rv_smul__86be5520494e
