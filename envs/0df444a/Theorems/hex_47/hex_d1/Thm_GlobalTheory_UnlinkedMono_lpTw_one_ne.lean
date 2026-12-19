-- Prove2me | Theorems.hex_47.hex_d1.Thm_GlobalTheory_UnlinkedMono_lpTw_one_ne
-- name    : GlobalTheory.UnlinkedMono.lpTw_one_ne
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T01:07:22.263088+00:00
-- url     : https://prove2.me/theorems/47d14dd3-a4da-5611-9c5a-fe841f40bf8e
-- title:
--   Unlinked Mono: lp Tw one ne
-- statement:
--   The Unlinked Mono construction uses the lp Tw one ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoMonodromyOfMemWeilDeligneListSum.lean#L39-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoMonodromyOfMemWeilDeligneListSum.lean#L39-L39

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Definitions.hex_18.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrow2
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_be.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnlinkedGLOutright
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatake
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_e2.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LpTwOneNe
import Definitions.hex_09.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMono0LpCharLpSp
import Definitions.hex_7f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NEqZeroOfSumList
import Definitions.hex_21.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NoMonodromyOfMemWeilDeligneListSum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_6d.Thm_GlobalTheory_WeilDeligne_WD_lpTw_one_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.GalOfCusp GlobalTheory.TheRec
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnlinkedMono
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.UnlinkedMono.lpTw_one_ne (x : WD h) (hx : 0 < x.lpDim) : x.lpTw 1 ≠ x := by sorry
