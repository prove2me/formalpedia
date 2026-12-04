-- Prove2me | Theorems.hex_13.hex_fc.Thm_P2M_GlobalTheory_TwLat_Unimod_mem_GLint_iff__4f9a02e9ae6f
-- name    : P2M_GlobalTheory_TwLat_Unimod_mem_GLint_iff__4f9a02e9ae6f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:16:00.972487+00:00
-- url     : https://prove2.me/theorems/13fc11af-8fd1-5889-9cab-7530f89360da
-- title:
--   P2 M Global Theory Tw Lat Unimod mem GLint iff  4f9a02e9ae6f: P2 M Global Theory Tw Lat Unimod mem GLint iff  4f9a02e9ae6f
-- statement:
--   The P2 M Global Theory Tw Lat Unimod mem GLint iff  4f9a02e9ae6f construction uses the P2 M Global Theory Tw Lat Unimod mem GLint iff  4f9a02e9ae6f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L16-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedNormIntegralIffLatticeUnimodular.lean#L16-L39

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

theorem P2M_GlobalTheory_TwLat_Unimod_mem_GLint_iff__4f9a02e9ae6f {L : Type} [Field L] (O : Subring L) {m : ℕ} (M : GL (Fin m) L) :
    M ∈ GLint (Fin m) O ↔ (∀ i j, M.val i j ∈ O) ∧ (∀ i j, (M⁻¹).val i j ∈ O) := by sorry

alias «GlobalTheory».«TwLat».«Unimod».«mem_GLint_iff'» := P2M_GlobalTheory_TwLat_Unimod_mem_GLint_iff__4f9a02e9ae6f
