-- Prove2me | Theorems.hex_02.hex_b1.Thm_GlobalTheory_TwLat_Unimod_herm_span_right
-- name    : GlobalTheory.TwLat.Unimod.herm_span_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:29:03.399762+00:00
-- url     : https://prove2.me/theorems/02b1d8c8-a738-5711-b7d6-adfef00cea6f
-- title:
--   Unimod: herm span right
-- statement:
--   The Unimod construction uses the herm span right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L74-L76

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormIntegralIffLatticeUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat
open Formalism.UG
open GlobalTheory.TwLat.Unimod
variable {K : GlobalTheory.UnitLemma.UQ} (B : GlobalTheory.UnitLemma.InvAlg K)

theorem GlobalTheory.TwLat.Unimod.herm_span_right {m : ℕ} (v : Fin m → B.A) (β y : B.A) (d : Fin m → K.E) :
    B.herm β y (∑ k, d k • v k) = ∑ k, K.c (d k) * B.herm β y (v k) := by sorry
