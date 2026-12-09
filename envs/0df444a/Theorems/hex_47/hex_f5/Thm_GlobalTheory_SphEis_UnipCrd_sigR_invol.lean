-- Prove2me | Theorems.hex_47.hex_f5.Thm_GlobalTheory_SphEis_UnipCrd_sigR_invol
-- name    : GlobalTheory.SphEis.UnipCrd.sigR_invol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:17:31.485857+00:00
-- url     : https://prove2.me/theorems/47f516c6-5669-5ba8-b53f-a00349b771cd
-- title:
--   Unip Crd: sig R invol
-- statement:
--   The Unip Crd construction uses the sig R invol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentRadicalPointWithCoords.lean#L71-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentRadicalPointWithCoords.lean#L71-L75

import Mathlib
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_3e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointPrescribedFrameImagesStatement
import Definitions.hex_ce.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemIsotropicUnipotentRadicalIffFrameStatement
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoords
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_92.hex_8e.Thm_GlobalTheory_ClassParam_sigR_invol
import Theorems.hex_db.hex_9f.Thm_GlobalTheory_Doubling_sigR_invol
import Theorems.hex_ac.hex_9b.Thm_GlobalTheory_SphEis_ColImg_sigR_invol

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
noncomputable section
open GlobalTheory GlobalTheory.SphEis GlobalTheory.SphEis.UnipCrd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)

theorem GlobalTheory.SphEis.UnipCrd.sigR_invol (h : IsCMExt F E σ) (x : AF F ⊗[F] E) : sigR (AF F) σ (sigR (AF F) σ x) = x := by sorry
