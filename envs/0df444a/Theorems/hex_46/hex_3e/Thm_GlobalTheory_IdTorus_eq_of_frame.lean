-- Prove2me | Theorems.hex_46.hex_3e.Thm_GlobalTheory_IdTorus_eq_of_frame
-- name    : GlobalTheory.IdTorus.eq_of_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T23:22:35.502366+00:00
-- url     : https://prove2.me/theorems/463e39ae-67a5-5e1c-a037-358769b089bf
-- title:
--   Id Torus: eq of frame
-- statement:
--   The Id Torus construction uses the eq of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElement.lean#L27-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitElementIsTorusElement.lean#L27-L57

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_3d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElement
import Theorems.hex_42.hex_16.Thm_Formalism_L2_Col_eq_of_frame
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
noncomputable section
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.IdTorus.eq_of_frame {n r : ℕ} {K : Type} [Field K] (τ : K →+* ℂ) {X Y : Matrix (Fin n) (Fin r) K}
    {P Q : Matrix (Fin r) (Fin n) K} (hPX : P * X = 0) (hPY : P * Y = 1) (hQX : Q * X = 1) (hQY : Q * Y = 0)
    {A : Matrix (Fin n) (Fin n) ℂ} {D D' : Matrix (Fin r) (Fin r) ℂ}
    (hX : A * X.map τ = X.map τ * D) (hY : A * Y.map τ = Y.map τ * D')
    (hz : ∀ z : Fin n → K, P *ᵥ z = 0 → Q *ᵥ z = 0 → A *ᵥ (fun i => τ (z i)) = fun i => τ (z i)) :
    A = 1 + X.map τ * (D - 1) * Q.map τ + Y.map τ * (D' - 1) * P.map τ := by sorry
