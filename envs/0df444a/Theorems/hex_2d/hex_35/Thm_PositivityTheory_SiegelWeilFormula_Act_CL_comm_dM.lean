-- Prove2me | Theorems.hex_2d.hex_35.Thm_PositivityTheory_SiegelWeilFormula_Act_CL_comm_dM
-- name    : PositivityTheory.SiegelWeilFormula.Act.CL.comm_dM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:03:53.632488+00:00
-- url     : https://prove2.me/theorems/2d352f12-c81e-599a-b6a6-17e65afdcebb
-- title:
--   CL: comm d M
-- statement:
--   The CL construction uses the comm d M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean#L48-L62

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
import Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {R : Type} [CommRing R] {n : ℕ} (i₀ : Fin n)

theorem PositivityTheory.SiegelWeilFormula.Act.CL.comm_dM (J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R)
    (hJ : ∀ u ∈ ({Sum.inl i₀, Sum.inr i₀} : Set (Fin n ⊕ Fin n)), ∀ v,
      J u v = (1 : Matrix _ _ R) u v ∧ J v u = (1 : Matrix _ _ R) v u) (x y : R) :
    J * dM i₀ x y = dM i₀ x y * J := by sorry
