-- Prove2me | Theorems.hex_18.hex_7e.Thm_GlobalTheory_T_witt_frame_orthogonal_complement_basis
-- name    : GlobalTheory.T.witt_frame_orthogonal_complement_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:46:29.004672+00:00
-- url     : https://prove2.me/theorems/187e91d9-d562-5242-8d06-360fc9ec9a2a
-- title:
--   T: witt frame orthogonal complement basis
-- statement:
--   The T construction uses the witt frame orthogonal complement basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameOrthogonalComplementBasisStatement.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameOrthogonalComplementBasisStatement.lean#L16-L24

import Mathlib
import Definitions.hex_bd.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalComplementBasis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_d9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsAdaptedLatticeFrame
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameOrthogonalComplementBasisStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.witt_frame_orthogonal_complement_basis : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E),
    IsCMExt F E σ → ∀ (n r : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (X Y : Matrix (Fin n) (Fin r) E), IsWittFrame σ J X Y →
    ∃ (m : ℕ) (I : Matrix (Fin n) (Fin m) E) (Q : Matrix (Fin m) (Fin n) E), m + 2 * r = n ∧
      cT (σ : E →+* E) I * J * X = 0 ∧ cT (σ : E →+* E) I * J * Y = 0 ∧
      cT (σ : E →+* E) X * J * I = 0 ∧ cT (σ : E →+* E) Y * J * I = 0 ∧
      Q * X = 0 ∧ Q * Y = 0 ∧ Q * I = 1 ∧ (cT (σ : E →+* E) I * J * I) * Q = cT (σ : E →+* E) I * J ∧
      X * (cT (σ : E →+* E) Y * J) + I * Q + Y * (cT (σ : E →+* E) X * J) = 1 ∧
      IsHermND σ (cT (σ : E →+* E) I * J * I) := by sorry
