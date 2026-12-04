-- Prove2me | Theorems.hex_29.hex_d4.Thm_Formalism_L2_Col_cq_inX_apply
-- name    : Formalism.L2.Col.cq_inX_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:22:20.106207+00:00
-- url     : https://prove2.me/theorems/29d4c054-acc0-52d9-9eec-3d6c717de511
-- title:
--   Col: cq in X apply
-- statement:
--   The Col construction uses the cq in X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L109-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L109-L111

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

theorem Formalism.L2.Col.cq_inX_apply (x : Fin n → k) (l : Fin (n + c)) : Loc.inX k n c x l = if h : l.1 < n then x ⟨l.1, h⟩ else 0 := by sorry
