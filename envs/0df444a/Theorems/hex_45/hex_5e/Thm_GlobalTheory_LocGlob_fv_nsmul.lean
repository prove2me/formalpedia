-- Prove2me | Theorems.hex_45.hex_5e.Thm_GlobalTheory_LocGlob_fv_nsmul
-- name    : GlobalTheory.LocGlob.fv_nsmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:23:45.359792+00:00
-- url     : https://prove2.me/theorems/455e98e5-9c9f-585c-81fb-dc8a55d0e5d8
-- title:
--   Loc Glob: fv nsmul
-- statement:
--   The Loc Glob construction uses the fv nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCongruenceIffCompletion.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeCongruenceIffCompletion.lean#L36-L39

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LocGlob
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.LocGlob.fv_nsmul (M : ℕ) (x : Fin n → E) : fv F (M • x) = M • fv F x := by sorry
