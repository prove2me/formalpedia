-- Prove2me | Theorems.hex_45.hex_62.Thm_GlobalTheory_Mem_Col2_JetEx_VacEqPf_vec_smulE
-- name    : GlobalTheory.Mem.Col2.JetEx.VacEqPf.vec_smulE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:48:46.94949+00:00
-- url     : https://prove2.me/theorems/4562a6f2-f308-5058-8691-114a81448a95
-- title:
--   Vac Eq Pf: vec smul E
-- statement:
--   The Vac Eq Pf construction uses the vec smul E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SmulLatMatOf.lean#L38-L40

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAlgOfFinite
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmulLatMatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.JetEx GlobalTheory.Mem.Col2.JetEx.VacEqPf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2.JetEx
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.Mem.Col2.JetEx.VacEqPf.vec_smulE {n : ℕ} (c : X.E) (x : Sp X.E n) : vec s (c • x) = s.iE c • vec s x := by sorry
