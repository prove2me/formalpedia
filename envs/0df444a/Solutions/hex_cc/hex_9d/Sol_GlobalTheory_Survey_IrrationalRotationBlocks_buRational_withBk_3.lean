-- Prove2me | solution 3 for GlobalTheory.Survey.IrrationalRotationBlocks.buRational_withBk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:25:58.110415+00:00
-- url     : https://prove2.me/submissions/d1ad754d-15cb-4bdf-b60b-7079497c57b4

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7b.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_IrrationalRotationBk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.IrrationalRotationBlocks
open Formalism.BasicNotions NumberField
theorem solution (D : D7) (B) : (withBk D B).BuRational ↔
    ∀ u (φ : (D.div.Nu u).V) (x : D.div.RR.V),
      D.what₂.Bu u (D.jN u φ) (D.jEE x) = D.what₂.embLL (B u φ x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.div.RR.V; try unfold D.jN; try unfold D.jEE; first | rfl | ring | abel | norm_num | simp_all | grind)
