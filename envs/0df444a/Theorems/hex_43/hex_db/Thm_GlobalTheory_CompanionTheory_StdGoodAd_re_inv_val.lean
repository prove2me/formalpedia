-- Prove2me | Theorems.hex_43.hex_db.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_inv_val
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.re_inv_val
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:34:20.873138+00:00
-- url     : https://prove2.me/theorems/43db5be5-7f8d-58a3-a0ab-c64631fc45a1
-- title:
--   Std Good Ad: re inv val
-- statement:
--   The Std Good Ad construction uses the re inv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L160-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L160-L163

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.StdGoodAd.re_inv_val (e : ι ≃ κ) (g : GL ι R) :
    (((re R e g)⁻¹ : GL κ R) : Matrix κ κ R) =
      ((g⁻¹ : GL ι R) : Matrix ι ι R).submatrix e.symm e.symm := by sorry
