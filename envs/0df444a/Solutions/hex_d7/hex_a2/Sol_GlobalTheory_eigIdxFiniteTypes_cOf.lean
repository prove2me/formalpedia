-- Prove2me | solution 1 for GlobalTheory.eigIdxFiniteTypes_cOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:35:54.844625+00:00
-- url     : https://prove2.me/submissions/1eea1e22-e263-4787-8dec-c82f5b3f7805

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_53.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigIdxFiniteTypesCOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (D : D7) (X : DivX D) (π : D.what₂.FT) :
    (eigIdxFiniteTypes D X).cOf π = π := rfl
end GlobalTheory
