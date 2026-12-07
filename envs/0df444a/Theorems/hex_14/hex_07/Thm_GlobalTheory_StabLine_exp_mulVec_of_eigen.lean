-- Prove2me | Theorems.hex_14.hex_07.Thm_GlobalTheory_StabLine_exp_mulVec_of_eigen
-- name    : GlobalTheory.StabLine.exp_mulVec_of_eigen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:07:22.252659+00:00
-- url     : https://prove2.me/theorems/14075677-2e79-532e-b10a-f3af74474717
-- title:
--   Stab Line: exp mul Vec of eigen
-- statement:
--   The Stab Line construction uses the exp mul Vec of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanOrbitExpEigenvector.lean#L20-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanOrbitExpEigenvector.lean#L20-L43

import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_e8.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanOrbitExpEigenvector
import Theorems.hex_9e.hex_b5.Thm_GlobalTheory_AutFunCompare_mat_extH
import Theorems.hex_57.hex_0c.Thm_GlobalTheory_AutFunCompare_sgW_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (tensNU tensNU_tmul extH)
open GlobalTheory.AutFunCompare (sgW sgW_mul mat_extH)
noncomputable section
open GlobalTheory GlobalTheory.StabLine

theorem GlobalTheory.StabLine.exp_mulVec_of_eigen {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (l : ℂ)
    (h : Z *ᵥ v = l • v) (t : ℝ) :
    NormedSpace.exp (t • Z) *ᵥ v = NormedSpace.exp ((t : ℂ) * l) • v := by sorry
