-- Prove2me | Theorems.hex_3e.hex_64.Thm_GlobalTheory_VanishLoc_at_uAt
-- name    : GlobalTheory.VanishLoc.at_uAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:44:42.578883+00:00
-- url     : https://prove2.me/theorems/3e64c81e-d6b8-5e53-95f2-7a8c481217d3
-- title:
--   Vanish Loc: at u At
-- statement:
--   The Vanish Loc construction uses the at u At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UAtMemIsoB.lean#L27-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UAtMemIsoB.lean#L27-L32

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.VanishLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n n₁ d d₁ : ℕ}

theorem GlobalTheory.VanishLoc.at_uAt (H : Plane E n n₁) (H' : Plane E d d₁) (v : Pl F) (t : Fv F v ⊗[F] E) : At (evFin F v) (uAt H H' v t) := by sorry
