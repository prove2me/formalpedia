-- Prove2me | Theorems.hex_04.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_tInv_mem_kGL
-- name    : GlobalTheory.CompanionTheory.CMMirror.tInv_mem_kGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:07.006819+00:00
-- url     : https://prove2.me/theorems/044a8cc2-7884-523f-950f-0ac11a63f004
-- title:
--   CMMirror: t Inv mem k GL
-- statement:
--   The CMMirror construction uses the t Inv mem k GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L140-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierMirabolic.lean#L140-L147

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.CMMirror.tInv_mem_kGL {E R : Type} [Field E] [CommRing R] (A : Ad E R) (κ : GL ι R) (h : κ ∈ A.kGL ι) :
    tInv κ ∈ A.kGL ι := by sorry
