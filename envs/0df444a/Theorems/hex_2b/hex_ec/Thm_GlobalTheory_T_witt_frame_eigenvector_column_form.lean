-- Prove2me | Theorems.hex_2b.hex_ec.Thm_GlobalTheory_T_witt_frame_eigenvector_column_form
-- name    : GlobalTheory.T.witt_frame_eigenvector_column_form
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:10:27.448475+00:00
-- url     : https://prove2.me/theorems/2bec7a6c-ab05-51fa-b0d4-3057e4b8401c
-- title:
--   T: witt frame eigenvector column form
-- statement:
--   The T construction uses the witt frame eigenvector column form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameEigenvectorColumnFormStatement.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameEigenvectorColumnFormStatement.lean#L11-L16

import Mathlib
import Definitions.hex_ad.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnForm
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameEigenvectorColumnFormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.witt_frame_eigenvector_column_form : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
    {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}, IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → ∀ {g : GAd σ J} {k : Fin r} (γ : AF F ⊗[F] E),
    (matHom _ σ J g⁻¹).1 *ᵥ (fun i => adMat F Y i k) = γ • (fun i => adMat F Y i k) → ∀ i,
    (adMat F (cT (σ : E →+* E) Y * J) * (matHom _ σ J g).1) k i =
      (adMat F (cT (σ : E →+* E) Y * J) * (matHom _ σ J g).1 * adMat F X) k k * adMat F (cT (σ : E →+* E) Y * J) k i := by sorry
