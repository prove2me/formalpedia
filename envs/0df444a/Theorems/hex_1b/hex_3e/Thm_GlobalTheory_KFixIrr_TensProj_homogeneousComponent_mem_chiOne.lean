-- Prove2me | Theorems.hex_1b.hex_3e.Thm_GlobalTheory_KFixIrr_TensProj_homogeneousComponent_mem_chiOne
-- name    : GlobalTheory.KFixIrr.TensProj.homogeneousComponent_mem_chiOne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:24:01.200027+00:00
-- url     : https://prove2.me/theorems/1b3ee607-7eb0-5a48-9a81-41521464b6dd
-- title:
--   Tens Proj: homogeneous Component mem chi One
-- statement:
--   The Tens Proj construction uses the homogeneous Component mem chi One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L111-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterPartTensorSpan.lean#L111-L115

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorPlaceActionInjective
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinFirst
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.TensProj
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.KFixIrr.TensProj.homogeneousComponent_mem_chiOne {P Q R S : ℕ} (x : ℚ) (f : Pol P Q R S) (hf : f ∈ chiOne P Q R S x) (n : ℕ) :
    homogeneousComponent n f ∈ chiOne P Q R S x := by sorry
