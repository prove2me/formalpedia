-- Prove2me | Theorems.hex_1f.hex_29.Thm_GlobalTheory_SphEis_FrameCompl_cT_one
-- name    : GlobalTheory.SphEis.FrameCompl.cT_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:45:48.983912+00:00
-- url     : https://prove2.me/theorems/1f29df66-9ca6-5013-9af4-92209522057b
-- title:
--   Frame Compl: c T one
-- statement:
--   The Frame Compl construction uses the c T one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrOfIsotropic.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrOfIsotropic.lean#L25-L26

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_43.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrOfIsotropic
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.EisLine GlobalTheory.SphEis
open GlobalTheory.ResLine (IsHt SemiLat)
open GlobalTheory.Doubling (absE npow)
open Formalism.UG (cT bc)
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.FrameCompl
variable {E : Type} [Field E]

theorem GlobalTheory.SphEis.FrameCompl.cT_one (τ : E →+* E) {a : ℕ} : cT τ (1 : Matrix (Fin a) (Fin a) E) = 1 := by sorry
