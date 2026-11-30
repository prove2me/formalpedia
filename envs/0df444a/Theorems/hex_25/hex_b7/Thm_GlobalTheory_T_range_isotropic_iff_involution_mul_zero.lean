-- Prove2me | Theorems.hex_25.hex_b7.Thm_GlobalTheory_T_range_isotropic_iff_involution_mul_zero
-- name    : GlobalTheory.T.range_isotropic_iff_involution_mul_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:33.284152+00:00
-- url     : https://prove2.me/theorems/25b7e2c4-fd2c-5b15-8650-a6213b665bc5
-- title:
--   T: range isotropic iff involution mul zero
-- statement:
--   The T construction uses the range isotropic iff involution mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RangeIsotropicIffInvolutionMulZeroStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RangeIsotropicIffInvolutionMulZeroStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZero
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_ea.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeIsotropicIffInvolutionMulZeroStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.range_isotropic_iff_involution_mul_zero : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (d : GL (Fin n) E) (π : Matrix (Fin n) (Fin n) E), LinearMap.range (Matrix.toLin' π) ≤ perpD (conjE E) d (LinearMap.range (Matrix.toLin' π)) ↔ sg d π * π = 0 := by sorry
