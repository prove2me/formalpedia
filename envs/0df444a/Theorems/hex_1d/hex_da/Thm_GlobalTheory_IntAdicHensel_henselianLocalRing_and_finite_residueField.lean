-- Prove2me | Theorems.hex_1d.hex_da.Thm_GlobalTheory_IntAdicHensel_henselianLocalRing_and_finite_residueField
-- name    : GlobalTheory.IntAdicHensel.henselianLocalRing_and_finite_residueField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:45:05.655505+00:00
-- url     : https://prove2.me/theorems/1dda7840-ba1d-5178-951e-4953c12762f2
-- title:
--   Int Adic Hensel: henselian Local Ring and finite residue Field
-- statement:
--   The Int Adic Hensel construction uses the henselian Local Ring and finite residue Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntegersHenselianFiniteResidue.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PadicIntegersHenselianFiniteResidue.lean#L10-L22

import Mathlib
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_dd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicIntegersHenselianFiniteResidue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain IsLocalRing
open GlobalTheory GlobalTheory.IntAdicHensel

theorem GlobalTheory.IntAdicHensel.henselianLocalRing_and_finite_residueField :
    ∀ (v : HeightOneSpectrum ℤ), HenselianLocalRing (v.adicCompletionIntegers ℚ) ∧
      Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by sorry
