-- Prove2me | Theorems.hex_23.hex_41.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_diag_id
-- name    : Formalism.FourierDecayAlt.P.NFx4.SX.diag_id
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:36:00.680649+00:00
-- url     : https://prove2.me/theorems/23414e7c-7c0b-56cb-8ec6-187ce3b5bb82
-- title:
--   SX: diag id
-- statement:
--   The SX construction uses the diag id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2743-L2755
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2743-L2755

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

theorem Formalism.FourierDecayAlt.P.NFx4.SX.diag_id (hND : ∀ m ∈ Icc 1 (P.k - 1), d.SS m * star (d.SS m) = d.κ fun ρ => ((M.NrmDown P m ρ : ℝ) : ℂ))
    (hR : ∀ u v : ℂ, (u - v) • (d.QQ u 0 1 * d.QQ v 1 0 - d.QQ v 1 0 * d.QQ u 0 1) =
      d.QQ u 1 1 * d.QQ v 0 0 - d.QQ v 1 1 * d.QQ u 0 0) (ρ : M.Ty P) (u v : ℂ) :
    ((u - v) * M.xC P ρ u * M.xC P ρ v) • ((d.L.GG * d.L.GG * (d.L.nabs * d.L.nab - d.L.nab * d.L.nabs) +
      (1 + u + v) • (d.L.ζ * d.L.ζb - d.L.GG)) * Pj d.κ ρ) = Cf ρ u v • Pj d.κ ρ := by sorry
