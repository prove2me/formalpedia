-- Prove2me | solution 1 for Formalism.L2.Col.reduction_column_standard_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:27.039757+00:00
-- url     : https://prove2.me/submissions/21f91454-3b7d-48e6-ba6d-8daed1a242f2

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_a4.hex_cc.Def_Formalism_LocalToGlobal_Columns_BlockTriangularMulVecMemPartialFlag
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_cd.hex_06.Def_Formalism_LocalToGlobal_Columns_ReductionColumnStandardBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [CommRing k] {n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} (hr : Loc.R1cond k n c r) {i : ℕ} (l : Fin (n + c))
    (hl : n + i ≤ l.1) : r (Loc.eN k (n + c) (n + i)) l = if l.1 = n + i then 1 else 0 := by
  have h := hr.2.2 i l (show ¬ (l.1 < n + i) by omega)
  rw [Pi.sub_apply, sub_eq_zero] at h
  rw [h]
  rfl
end Formalism.L2.Col
