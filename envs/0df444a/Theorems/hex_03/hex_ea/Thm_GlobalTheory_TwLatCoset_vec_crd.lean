-- Prove2me | Theorems.hex_03.hex_ea.Thm_GlobalTheory_TwLatCoset_vec_crd
-- name    : GlobalTheory.TwLatCoset.vec_crd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:15:31.37233+00:00
-- url     : https://prove2.me/theorems/03eaeaf9-e3d7-5e04-a60f-d67fec2e381b
-- title:
--   Tw Lat Coset: vec crd
-- statement:
--   The Tw Lat Coset construction uses the vec crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpannedByGLColumnsEqIffGLintCoset.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSpannedByGLColumnsEqIffGLintCoset.lean#L21-L22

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

theorem GlobalTheory.TwLatCoset.vec_crd (a : B.A) : vec e b (crd e b a) = a := by sorry
