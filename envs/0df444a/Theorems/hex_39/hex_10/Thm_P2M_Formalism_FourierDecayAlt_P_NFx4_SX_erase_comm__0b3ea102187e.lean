-- Prove2me | Theorems.hex_39.hex_10.Thm_P2M_Formalism_FourierDecayAlt_P_NFx4_SX_erase_comm__0b3ea102187e
-- name    : P2M_Formalism_FourierDecayAlt_P_NFx4_SX_erase_comm__0b3ea102187e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:18:45.953759+00:00
-- url     : https://prove2.me/theorems/391004a9-a6c4-58be-b5fb-4b77d2110fb9
-- title:
--   P2 M Formalism Fourier Decay Alt P NFx4 SX erase comm  0b3ea102187e: P2 M Formalism Fourier Decay Alt P NFx4 SX erase comm  0b3ea102187e
-- statement:
--   The P2 M Formalism Fourier Decay Alt P NFx4 SX erase comm  0b3ea102187e construction uses the P2 M Formalism Fourier Decay Alt P NFx4 SX erase comm  0b3ea102187e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2195-L2195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/NormalFormOrderZeroOfParts.lean#L2195-L2195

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

theorem P2M_Formalism_FourierDecayAlt_P_NFx4_SX_erase_comm__0b3ea102187e (s : Finset ℕ) (a b : ℕ) : (s.erase a).erase b = (s.erase b).erase a := by sorry

alias «Formalism».«FourierDecayAlt».«P».«NFx4».«SX».«erase_comm'» := P2M_Formalism_FourierDecayAlt_P_NFx4_SX_erase_comm__0b3ea102187e
