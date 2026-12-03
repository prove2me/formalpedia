-- Prove2me | Theorems.hex_14.hex_4a.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_mixed1
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.blk_mixed1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:48:22.745476+00:00
-- url     : https://prove2.me/theorems/144a73b8-6aee-544e-9ce2-95b32058ea59
-- title:
--   SX: blk mixed1
-- statement:
--   The SX construction uses the blk mixed1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2104-L2135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2104-L2135

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ σ : M.Ty P} (hσ : Off (ee j + -ee l) ρ σ)
include hl hj hjl hσ

theorem Formalism.FourierDecayAlt.P.NFx4.SX.blk_mixed1 (u v : ℂ) :
    Pj d.κ σ * (d.QQ u 0 1 * d.QQ v 1 0) * Pj d.κ ρ =
      (M.xEx P {l} σ u * M.xEx P {j} ρ v) • (Pj d.κ σ * (star (d.SS l) * d.SS j) * Pj d.κ ρ) := by sorry
