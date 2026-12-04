-- Prove2me | Theorems.hex_3e.hex_05.Thm_GlobalTheory_TwLat_Unimod_invT_mem
-- name    : GlobalTheory.TwLat.Unimod.invT_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:28:22.081766+00:00
-- url     : https://prove2.me/theorems/3e05aa1b-4874-544d-ae27-371039cd0b2b
-- title:
--   Unimod: inv T mem
-- statement:
--   The Unimod construction uses the inv T mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L167-L174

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

theorem GlobalTheory.TwLat.Unimod.invT_mem {L : Type} [Field L] (O : Subring L) {a : ℕ} {x : GL (Fin a) L} (hx : x ∈ GLint (Fin a) O) :
    invT a L x ∈ GLint (Fin a) O := by sorry
