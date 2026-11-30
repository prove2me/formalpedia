-- Prove2me | Theorems.hex_24.hex_ef.Thm_Formalism_ELL_VeluIntegrality_veluU_mem
-- name    : Formalism.ELL.VeluIntegrality.veluU_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T18:18:52.254788+00:00
-- url     : https://prove2.me/theorems/24efa9b3-3563-470b-894a-57c7bc200314
-- title:
--   Velu Integrality: velu U mem
-- statement:
--   The Velu Integrality construction uses the velu U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/VeluInt.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/VeluInt.lean#L56-L60

import Definitions.hex_5c.hex_6a.Def_Formalism_EllipticTorsion_VeluIntegralModel
import Definitions.hex_60.hex_7b.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_VeluInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.VeluIntegrality
variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem Formalism.ELL.VeluIntegrality.veluU_mem (W : WeierstrassCurve K) (hW : IntegralModel W) {x y : K}
    (hx : x ∈ (ball : Subring K)) (hy : y ∈ (ball : Subring K)) :
    veluU W x y ∈ (ball : Subring K) := by sorry
