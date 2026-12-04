-- Prove2me | Theorems.hex_14.hex_fe.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_FL_frame_at
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.frame_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T04:20:35.85748+00:00
-- url     : https://prove2.me/theorems/14fe989b-e33b-516f-a3c8-fe7c3a6a5877
-- title:
--   FL: frame at
-- statement:
--   The FL construction uses the frame at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L182-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoFrameLoc.lean#L182-L206

import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
import Definitions.hex_38.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKapNrmW
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Definitions.hex_cd.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoFrameLoc
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.FL.frame_at {z e₀ b : Fin (2 * r + k + 1) → ℂ} {m : ℕ} {F : Fin m → Fin (2 * r + k + 1) → ℂ}
    (hF : IsFrameOf k r [z, e₀] F) (he₀ : InW k r z e₀) (he : herm (Hpk k r) e₀ e₀ = 1)
    (hb : InW k r z b) (hN : 0 < (herm (Hpk k r) b b).re) (hs : herm (Hpk k r) b e₀ ≠ 0) :
    IsFrameOf k r [z, b] (fun t => hh k r (uu k r e₀ b) (F t)) := by sorry
