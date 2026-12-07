-- Prove2me | Theorems.hex_29.hex_fb.Thm_GlobalTheory_JacLineGL_scalEquiv_rep
-- name    : GlobalTheory.JacLineGL.scalEquiv_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:32:08.99423+00:00
-- url     : https://prove2.me/theorems/29fb7d88-d250-522c-b7f4-1450a58984d1
-- title:
--   Jac Line GL: scal Equiv rep
-- statement:
--   The Jac Line GL construction uses the scal Equiv rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUnique.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUnique.lean#L53-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquetStatement
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KSplit GlobalTheory.RankFibre GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.JacLineGL.scalEquiv_rep (ν β : kˣ →* ℂˣ) (a b : ℕ) (g x : GL (Fin (a + b)) k) (F : PSp ν β a b) :
    (scalEquiv ν β a b (pRep ν β a b g F) : GL (Fin (a + b)) k → ℂ) x =
      (scalEquiv ν β a b F : GL (Fin (a + b)) k → ℂ) (x * g) := by sorry
