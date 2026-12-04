-- Prove2me | Theorems.hex_01.hex_f1.Thm_Formalism_L2_Col_cq_r_XRow
-- name    : Formalism.L2.Col.cq_r_XRow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:34.298211+00:00
-- url     : https://prove2.me/theorems/01f18a88-c7bb-5649-b96f-6f76ea6028b4
-- title:
--   Col: cq r XRow
-- statement:
--   The Col construction uses the cq r XRow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L168-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReductionColumnStandardBasis.lean#L168-L173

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

theorem Formalism.L2.Col.cq_r_XRow {r : (Fin (n + c) → k) ≃ₗ[k] (Fin (n + c) → k)} {g : (Fin n → k) ≃ₗ[k] (Fin n → k)}
    (hg : ∀ x, r (Loc.inX k n c x) = Loc.inX k n c (g x)) (z : Fin (n + c) → k) (l : Fin n) :
    r z (Fin.castAdd c l) = g (fun j => z (Fin.castAdd c j)) l +
      ∑ i : Fin c, z (Fin.natAdd n i) * r (Loc.eN k (n + c) (n + i.1)) (Fin.castAdd c l) := by sorry
