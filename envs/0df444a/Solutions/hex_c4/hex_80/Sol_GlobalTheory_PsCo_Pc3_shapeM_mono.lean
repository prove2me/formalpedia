-- Prove2me | solution 1 for GlobalTheory.PsCo.Pc3.shapeM_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:42.657477+00:00
-- url     : https://prove2.me/submissions/58a5779b-e919-41b6-811f-36b5d8b9061c

import Mathlib
import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Definitions.hex_82.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteUnitaryLieAlgebraMemIffEntriesStatement
import Definitions.hex_48.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousExpGAndToMInv
import Definitions.hex_8b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRinvUJ
import Definitions.hex_f5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTraceSmul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set GlobalTheory.Orb GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary
open Formalism.REAL (UJ KG toM toMK muK expG inG)
open GlobalTheory.PsCo.Pc1
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.Pc3
namespace GlobalTheory.PsCo.Pc3
theorem _root_.solution {n : ℕ} (ε : Fin n → Bool) {d d' : ℕ} (h : d ≤ d') : ShapeM ε d ≤ ShapeM ε d' :=
  Submodule.span_mono fun _ ⟨H, P, hH, hP, e⟩ => ⟨H, P, hH, hP.trans h, e⟩
end GlobalTheory.PsCo.Pc3
