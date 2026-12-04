-- Prove2me | Theorems.hex_3d.hex_65.Thm_GlobalTheory_TwLat_Unimod_invT_mem_iff
-- name    : GlobalTheory.TwLat.Unimod.invT_mem_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:30:22.162724+00:00
-- url     : https://prove2.me/theorems/3d654cf3-1b11-5fb3-a147-5ff25b4b20d9
-- title:
--   Unimod: inv T mem iff
-- statement:
--   The Unimod construction uses the inv T mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L176-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L176-L178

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

theorem GlobalTheory.TwLat.Unimod.invT_mem_iff {L : Type} [Field L] (O : Subring L) {a : ℕ} (x : GL (Fin a) L) :
    invT a L x ∈ GLint (Fin a) O ↔ x ∈ GLint (Fin a) O := by sorry
