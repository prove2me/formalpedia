-- Prove2me | Theorems.hex_22.hex_61.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_term_12_21
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.term_12_21
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:48:23.515954+00:00
-- url     : https://prove2.me/theorems/2261f0ea-deff-5d62-84ce-6de2c8819ca9
-- title:
--   SX: term 12 21
-- statement:
--   The SX construction uses the term 12 21 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1812-L1829
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L1812-L1829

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

theorem Formalism.FourierDecayAlt.P.NFx4.SX.term_12_21 (Y Y' : ℂ) (ρ : M.Ty P) (m i : ℕ) (hm : m ∈ Icc 1 (P.k - 1)) (hi : i ∈ Icc 1 (P.k - 1)) :
    Pj d.κ ρ * (d.κ (fun ρ => M.xEx P {m} ρ Y) * star (d.SS m) * (d.SS i * d.κ (fun ρ => M.xEx P {i} ρ Y'))) *
      Pj d.κ ρ = if m = i then (M.xEx P {m} ρ Y * M.xEx P {m} ρ Y') • (star (d.SS m) * d.SS m * Pj d.κ ρ)
        else 0 := by sorry
