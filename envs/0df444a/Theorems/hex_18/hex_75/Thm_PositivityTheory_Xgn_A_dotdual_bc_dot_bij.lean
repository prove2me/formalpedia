-- Prove2me | Theorems.hex_18.hex_75.Thm_PositivityTheory_Xgn_A_dotdual_bc_dot_bij
-- name    : PositivityTheory.Xgn.A_dotdual_bc.dot_bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:56:27.312102+00:00
-- url     : https://prove2.me/theorems/187535e3-5860-5785-b51f-dc29c71067b1
-- title:
--   A dotdual bc: dot bij
-- statement:
--   The A dotdual bc construction uses the dot bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XDotdualBc.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XDotdualBc.lean#L16-L22

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_dotdual_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]

theorem PositivityTheory.Xgn.A_dotdual_bc.dot_bij (m : ℕ) : Function.Bijective (dotProductBilin Ω Ω (m := Fin m) (A := Ω)).flip := by sorry
