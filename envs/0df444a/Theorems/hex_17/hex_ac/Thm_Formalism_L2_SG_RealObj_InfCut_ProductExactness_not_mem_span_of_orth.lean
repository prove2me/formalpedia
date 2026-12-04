-- Prove2me | Theorems.hex_17.hex_ac.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_not_mem_span_of_orth
-- name    : Formalism.L2.SG.RealObj.InfCut.ProductExactness.not_mem_span_of_orth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T14:47:02.742157+00:00
-- url     : https://prove2.me/theorems/17acdea9-fbd6-573f-99db-11571ed60aa8
-- title:
--   Product Exactness: not mem span of orth
-- statement:
--   The Product Exactness construction uses the not mem span of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameWZeroExists.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFrameWZeroExists.lean#L75-L82

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.ProductExactness.not_mem_span_of_orth (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (hez : ∀ a, hJ ε (e a) z = 0)
    (hzz : hJ ε z z ≠ 0) : z ∉ Submodule.span ℂ (Set.range e) := by sorry
