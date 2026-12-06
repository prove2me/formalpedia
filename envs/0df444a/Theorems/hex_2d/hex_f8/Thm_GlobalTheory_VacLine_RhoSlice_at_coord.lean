-- Prove2me | Theorems.hex_2d.hex_f8.Thm_GlobalTheory_VacLine_RhoSlice_at_coord
-- name    : GlobalTheory.VacLine.RhoSlice.at_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:45:30.519525+00:00
-- url     : https://prove2.me/theorems/2df85afb-867c-5a70-8bd4-91b940740cef
-- title:
--   Rho Slice: at coord
-- statement:
--   The Rho Slice construction uses the at coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilRepSliceFiniteOp.lean#L58-L68

import Mathlib
import Definitions.hex_4e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvFinMkPt
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepSliceFiniteOp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.FinComm GlobalTheory.VacLine
open GlobalTheory GlobalTheory.VacLine GlobalTheory.VacLine.RhoSlice

theorem GlobalTheory.VacLine.RhoSlice.at_coord {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W) {v : Pl F} {w : Matrix (Fin n) (Fin d) (AE F E)}
    (hw : At (evFin F v) w) (i : Fin n × Fin d) :
    At (evFin F v) ((M.co.e w).1 i) ∧ At (evFin F v) ((M.co.e w).2 i) := by sorry
