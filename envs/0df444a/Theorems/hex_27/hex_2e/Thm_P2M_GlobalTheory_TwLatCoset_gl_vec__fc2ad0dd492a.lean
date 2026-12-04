-- Prove2me | Theorems.hex_27.hex_2e.Thm_P2M_GlobalTheory_TwLatCoset_gl_vec__fc2ad0dd492a
-- name    : P2M_GlobalTheory_TwLatCoset_gl_vec__fc2ad0dd492a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T20:15:04.737735+00:00
-- url     : https://prove2.me/theorems/272e3269-3753-5a81-9686-eefd6db73a60
-- title:
--   P2 M Global Theory Tw Lat Coset gl vec  fc2ad0dd492a: P2 M Global Theory Tw Lat Coset gl vec  fc2ad0dd492a
-- statement:
--   The P2 M Global Theory Tw Lat Coset gl vec  fc2ad0dd492a construction uses the P2 M Global Theory Tw Lat Coset gl vec  fc2ad0dd492a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpannedByGLColumnsEqIffGLintCoset.lean#L53-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpannedByGLColumnsEqIffGLintCoset.lean#L53-L55

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_a5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpannedByGLColumnsEqIffGLintCoset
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
open GlobalTheory GlobalTheory.TwLatCoset
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {K : GlobalTheory.UnitLemma.UQ}
  (e : K.E ≃+* w.adicCompletion E) {B : GlobalTheory.UnitLemma.InvAlg K} {m : ℕ} (b : Module.Basis (Fin m) K.E B.A)

theorem P2M_GlobalTheory_TwLatCoset_gl_vec__fc2ad0dd492a (h : GL (Fin m) (w.adicCompletion E)) (z : Fin m → w.adicCompletion E) :
    (↑h : Matrix (Fin m) (Fin m) (w.adicCompletion E)) *ᵥ ((↑h⁻¹ : Matrix (Fin m) (Fin m) (w.adicCompletion E)) *ᵥ z) = z := by sorry

alias «GlobalTheory».«TwLatCoset».«gl_vec'» := P2M_GlobalTheory_TwLatCoset_gl_vec__fc2ad0dd492a
