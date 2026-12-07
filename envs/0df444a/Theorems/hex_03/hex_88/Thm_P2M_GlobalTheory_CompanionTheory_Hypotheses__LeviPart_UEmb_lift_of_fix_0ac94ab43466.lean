-- Prove2me | Theorems.hex_03.hex_88.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_lift_of_fix_0ac94ab43466
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_lift_of_fix_0ac94ab43466
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:35.05849+00:00
-- url     : https://prove2.me/theorems/038856f9-f609-5e4a-81a9-1f1706526e38
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb lift of fix 0ac94ab43466: P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb lift of fix 0ac94ab43466
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb lift of fix 0ac94ab43466 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UEmb lift of fix 0ac94ab43466 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousConjBlockEmbedding.lean#L24-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousConjBlockEmbedding.lean#L24-L57

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_59.hex_b3.Thm_Formalism_L2_Fam_ThC_embU
import Theorems.hex_4b.hex_12.Thm_Formalism_L2_Fam_ThC_frame_rel
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_Fam_ThC_perp_rel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb
open Formalism.L2.Fam.ThC (colM colM_vec frameMat_eq frame_rel perp_rel prM coM embU)
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY ind)
open Formalism.UG (cT)
variable {R : Type} [CommRing R] {a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_lift_of_fix_0ac94ab43466 (s : R →+* R) {M : Matrix (Fin a) (Fin b) R} {P : Matrix (Fin b) (Fin a) R}
    {Q G H J : Matrix (Fin a) (Fin a) R} {K : Matrix (Fin b) (Fin b) R}
    (hMP : M * P + Q = 1) (hPM : P * M = 1) (hGQ : G * Q = Q) (hQG : Q * G = Q) (hGH : G * H = 1) (hHG : H * G = 1)
    (hU : cT s G * J * G = J) (hK : cT s M * J * M = K) :
    (P * G * M) * (P * H * M) = 1 ∧ (P * H * M) * (P * G * M) = 1 ∧ M * (P * G * M) = G * M ∧
      cT s (P * G * M) * K * (P * G * M) = K := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UEmb».«lift_of_fix» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_lift_of_fix_0ac94ab43466
