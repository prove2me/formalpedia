-- Prove2me | Theorems.hex_2c.hex_75.Thm_DiscreteGroups_sglob_DzType_cellFun_eq
-- name    : DiscreteGroups.sglob.DzType.cellFun_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:08.911226+00:00
-- url     : https://prove2.me/theorems/2c7598f4-f79f-5ca0-8875-6893a5f3953e
-- title:
--   Dz Type: cell Fun eq
-- statement:
--   The Dz Type construction uses the cell Fun eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean#L47-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzGenVec.lean#L47-L68

import Mathlib
import Definitions.hex_05.hex_b1.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenDefs
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Definitions.hex_ae.hex_50.Def_Development_DiscreteGroups_GlobalIrreducibility_ValuationUnitriLt
import Definitions.hex_1b.hex_f7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
variable (S : Subgroup (GL (Fin m) k))
variable {S}

theorem DiscreteGroups.sglob.DzType.cellFun_eq (hS4 : ∀ y ∈ S, ∀ a, valuation k (((y : GL (Fin m) k) : Matrix (Fin m) (Fin m) k) a a) = 1)
    (p : parab k (eOne m)) {y : GL (Fin m) k} (hy : y ∈ S) :
    cellFun S ((p : GL (Fin m) k) * wRev k m * y) = dl p := by sorry
