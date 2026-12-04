-- Prove2me | Theorems.hex_26.hex_c9.Thm_Formalism_L2_Col_clS_ext
-- name    : Formalism.L2.Col.clS_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:34.848174+00:00
-- url     : https://prove2.me/theorems/26c945c0-9221-562d-bb20-51522b6e2f2e
-- title:
--   Col: cl S ext
-- statement:
--   The Col construction uses the cl S ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L115-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FreePointColumnFormula.lean#L115-L118

import Definitions.hex_ef.hex_01.Def_Formalism_LocalToGlobal_Columns_ReductionExistsInLatticeStabilizerHolds
import Definitions.hex_1f.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnfoldingEquivalence_CompSymmComp
import Definitions.hex_15.hex_c8.Def_Formalism_LocalToGlobal_Columns_FreePointColumnFormula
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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n' n c : ℕ}

theorem Formalism.L2.Col.clS_ext {N M : ℕ} {f f' : Sp E N →ₗ[E] Sp E M} (h : ∀ s l, f (Pi.single s 1) l = f' (Pi.single s 1) l) : f = f' := by sorry
