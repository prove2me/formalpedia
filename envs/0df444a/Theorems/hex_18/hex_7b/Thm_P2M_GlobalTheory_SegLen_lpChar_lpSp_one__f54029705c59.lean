-- Prove2me | Theorems.hex_18.hex_7b.Thm_P2M_GlobalTheory_SegLen_lpChar_lpSp_one__f54029705c59
-- name    : P2M_GlobalTheory_SegLen_lpChar_lpSp_one__f54029705c59
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:52:54.182486+00:00
-- url     : https://prove2.me/theorems/187b10f3-cd2a-5743-9d86-2fa8ca34fe41
-- title:
--   P2 M Global Theory Seg Len lp Char lp Sp one  f54029705c59: P2 M Global Theory Seg Len lp Char lp Sp one  f54029705c59
-- statement:
--   The P2 M Global Theory Seg Len lp Char lp Sp one  f54029705c59 construction uses the P2 M Global Theory Seg Len lp Char lp Sp one  f54029705c59 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotMono0LpCharLpSp.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotMono0LpCharLpSp.lean#L34-L42

import Mathlib
import Definitions.hex_16.hex_68.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GaloisRepOfPolarizedCuspidal_01f9d9e3e6759a94
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Definitions.hex_18.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedGaloisRepNarrow2
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_be.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnlinkedGLOutright
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RecProductSpehSatake
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
import Definitions.hex_9d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TemperedRepTemperedParameter
import Definitions.hex_09.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotMono0LpCharLpSp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open scoped TensorProduct
open GlobalTheory GlobalTheory.SegLen
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem P2M_GlobalTheory_SegLen_lpChar_lpSp_one__f54029705c59 (x : WD h) : x.lpChar (WD.lpSp h 1) = x := by sorry

alias «GlobalTheory».«SegLen».«lpChar_lpSp_one'» := P2M_GlobalTheory_SegLen_lpChar_lpSp_one__f54029705c59
