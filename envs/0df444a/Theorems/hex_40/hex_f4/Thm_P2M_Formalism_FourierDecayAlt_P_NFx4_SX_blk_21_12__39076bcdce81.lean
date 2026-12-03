-- Prove2me | Theorems.hex_40.hex_f4.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12__39076bcdce81
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12__39076bcdce81
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:57:30.130074+00:00
-- url     : https://prove2.me/theorems/40f4edb1-bb56-5b2d-a397-7424d7d265b3
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 SX blk 21 12  39076bcdce81: P2 M Formalism Fourier Decay Alt P NFx4 SX blk 21 12  39076bcdce81
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 SX blk 21 12  39076bcdce81 construction uses the P2 M Formalism Fourier Decay Alt P NFx4 SX blk 21 12  39076bcdce81 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2692-L2712
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2692-L2712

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

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12__39076bcdce81 (hND : ∀ m ∈ Icc 1 (P.k - 1), d.SS m * star (d.SS m) = d.κ fun ρ => ((M.NrmDown P m ρ : ℝ) : ℂ))
    (u v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.QQ v 1 0 * d.QQ u 0 1) * Pj d.κ ρ =
      (M.xC P ρ v * M.xC P ρ u) • (d.L.GG * d.L.l0 v * d.L.GG * d.L.m0 u * Pj d.κ ρ) +
      (∑ m ∈ Icc 1 (P.k - 1), cdn ρ m v u * ((M.NrmDown P m ρ : ℝ) : ℂ)) • Pj d.κ ρ := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«SX».«blk_21_12'» := P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12__39076bcdce81
