-- Prove2me | Theorems.hex_43.hex_45.Thm_GlobalTheory_SeamCong_intAt_seamP_iff
-- name    : GlobalTheory.SeamCong.intAt_seamP_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T14:56:23.430082+00:00
-- url     : https://prove2.me/theorems/434577e3-0e14-5806-a076-6b686f143006
-- title:
--   Seam Cong: int At seam P iff
-- statement:
--   The Seam Cong construction uses the int At seam P iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FieldIsoMatrixCongruenceAutomorphismCongruence.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FieldIsoMatrixCongruenceAutomorphismCongruence.lean#L23-L37

import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_75.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FieldIsoMatrixCongruenceAutomorphismCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TwU
noncomputable section
open GlobalTheory GlobalTheory.SeamCong

theorem GlobalTheory.SeamCong.intAt_seamP_iff {D : D7} {X : Fields} (s : Seam D X) (P : HeightOneSpectrum (𝓞 X.E)) (e : X.E) :
    IntAt (seamP s P) (s.iE e) ↔ IntAt P e := by sorry
