-- Prove2me | solution 1 for Kissing4Arithmetic.evaluate_reduced
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T22:13:21.003648+00:00
-- url     : https://prove2.me/submissions/09d0f76c-d3e7-47d6-97b6-f50414462010

import Definitions.hex_96.hex_5a.Def_KissingNumberFourSymmetricTerms
import Theorems.hex_ed.hex_83.Thm_Kissing4Arithmetic_evaluate_symmetric_blocks_0_through_3
import Theorems.hex_a0.hex_95.Thm_Kissing4Arithmetic_evaluate_symmetric_blocks_4_through_7

set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

namespace Kissing4Arithmetic
open Finset

private theorem sym_eval_0 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms0 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 0) u v t :=
  (evaluate_symmetric_blocks_0_through_3 u v t).1

private theorem sym_eval_1 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms1 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 1) u v t :=
  (evaluate_symmetric_blocks_0_through_3 u v t).2.1

private theorem sym_eval_2 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms2 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 2) u v t :=
  (evaluate_symmetric_blocks_0_through_3 u v t).2.2.1

private theorem sym_eval_3 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms3 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 3) u v t :=
  (evaluate_symmetric_blocks_0_through_3 u v t).2.2.2

private theorem sym_eval_4 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms4 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 4) u v t :=
  (evaluate_symmetric_blocks_4_through_7 u v t).1

private theorem sym_eval_5 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms5 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 5) u v t :=
  (evaluate_symmetric_blocks_4_through_7 u v t).2.1

private theorem sym_eval_6 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms6 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 6) u v t :=
  (evaluate_symmetric_blocks_4_through_7 u v t).2.2.1

private theorem sym_eval_7 (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.symTerms7 u v t =
      12884901888 * Kissing4Arithmetic.average (Kissing4Arithmetic.block 7) u v t :=
  (evaluate_symmetric_blocks_4_through_7 u v t).2.2.2

def fullTerms : List Term := symTerms0 ++ symTerms1 ++ symTerms2 ++ symTerms3 ++ symTerms4 ++ symTerms5 ++ symTerms6 ++ symTerms7

def symmetricTerms : List Term := [
  ⟨0, 0, 0, -13469292⟩,
  ⟨0, 0, 1, -6514686⟩,
  ⟨0, 0, 2, -44138032⟩,
  ⟨0, 0, 3, 49032656⟩,
  ⟨0, 0, 4, 142080028⟩,
  ⟨0, 0, 5, -40838766⟩,
  ⟨0, 0, 6, -82692480⟩,
  ⟨0, 0, 7, 96462556⟩,
  ⟨0, 1, 0, -6514686⟩,
  ⟨0, 1, 1, -393050⟩,
  ⟨0, 1, 2, -40500048⟩,
  ⟨0, 1, 3, 63536280⟩,
  ⟨0, 1, 4, 15784298⟩,
  ⟨0, 1, 5, -15074754⟩,
  ⟨0, 1, 6, 7987972⟩,
  ⟨0, 1, 7, 28308852⟩,
  ⟨0, 2, 0, -44138032⟩,
  ⟨0, 2, 1, -40500048⟩,
  ⟨0, 2, 2, 113185062⟩,
  ⟨0, 2, 3, 141806392⟩,
  ⟨0, 2, 4, -242670900⟩,
  ⟨0, 2, 5, -55487308⟩,
  ⟨0, 2, 6, 227565542⟩,
  ⟨0, 2, 7, 159222220⟩,
  ⟨0, 3, 0, 49032656⟩,
  ⟨0, 3, 1, 63536280⟩,
  ⟨0, 3, 2, 141806392⟩,
  ⟨0, 3, 3, -625965074⟩,
  ⟨0, 3, 4, -258040884⟩,
  ⟨0, 3, 5, 277367256⟩,
  ⟨0, 3, 6, 154863836⟩,
  ⟨0, 3, 7, -30629806⟩,
  ⟨0, 4, 0, 142080028⟩,
  ⟨0, 4, 1, 15784298⟩,
  ⟨0, 4, 2, -242670900⟩,
  ⟨0, 4, 3, -258040884⟩,
  ⟨0, 4, 4, 728833852⟩,
  ⟨0, 4, 5, 109982856⟩,
  ⟨0, 4, 6, -19175296⟩,
  ⟨0, 4, 7, -33427216⟩,
  ⟨0, 5, 0, -40838766⟩,
  ⟨0, 5, 1, -15074754⟩,
  ⟨0, 5, 2, -55487308⟩,
  ⟨0, 5, 3, 277367256⟩,
  ⟨0, 5, 4, 109982856⟩,
  ⟨0, 5, 5, 94577788⟩,
  ⟨0, 5, 6, 483442816⟩,
  ⟨0, 5, 7, -137911064⟩,
  ⟨0, 6, 0, -82692480⟩,
  ⟨0, 6, 1, 7987972⟩,
  ⟨0, 6, 2, 227565542⟩,
  ⟨0, 6, 3, 154863836⟩,
  ⟨0, 6, 4, -19175296⟩,
  ⟨0, 6, 5, 483442816⟩,
  ⟨0, 6, 6, -176729392⟩,
  ⟨0, 6, 7, 50413152⟩,
  ⟨0, 7, 0, 96462556⟩,
  ⟨0, 7, 1, 28308852⟩,
  ⟨0, 7, 2, 159222220⟩,
  ⟨0, 7, 3, -30629806⟩,
  ⟨0, 7, 4, -33427216⟩,
  ⟨0, 7, 5, -137911064⟩,
  ⟨0, 7, 6, 50413152⟩,
  ⟨0, 7, 7, 94034080⟩,
  ⟨1, 0, 0, -6514686⟩,
  ⟨1, 0, 1, -393050⟩,
  ⟨1, 0, 2, -40500048⟩,
  ⟨1, 0, 3, 63536280⟩,
  ⟨1, 0, 4, 15784298⟩,
  ⟨1, 0, 5, -15074754⟩,
  ⟨1, 0, 6, 7987972⟩,
  ⟨1, 0, 7, 28308852⟩,
  ⟨1, 1, 0, -393050⟩,
  ⟨1, 1, 1, -8349744⟩,
  ⟨1, 1, 2, 20386516⟩,
  ⟨1, 1, 3, 244582312⟩,
  ⟨1, 1, 4, -224034138⟩,
  ⟨1, 1, 5, -122061592⟩,
  ⟨1, 1, 6, -92318944⟩,
  ⟨1, 2, 0, -40500048⟩,
  ⟨1, 2, 1, 20386516⟩,
  ⟨1, 2, 2, 489541504⟩,
  ⟨1, 2, 3, -344140332⟩,
  ⟨1, 2, 4, -132743932⟩,
  ⟨1, 2, 5, -102969544⟩,
  ⟨1, 2, 6, -273665860⟩,
  ⟨1, 3, 0, 63536280⟩,
  ⟨1, 3, 1, 244582312⟩,
  ⟨1, 3, 2, -344140332⟩,
  ⟨1, 3, 3, -1271282816⟩,
  ⟨1, 3, 4, 1651001092⟩,
  ⟨1, 3, 5, -484916816⟩,
  ⟨1, 3, 6, -311426704⟩,
  ⟨1, 4, 0, 15784298⟩,
  ⟨1, 4, 1, -224034138⟩,
  ⟨1, 4, 2, -132743932⟩,
  ⟨1, 4, 3, 1651001092⟩,
  ⟨1, 4, 4, -2172668104⟩,
  ⟨1, 4, 5, -1407541696⟩,
  ⟨1, 4, 6, 979787968⟩,
  ⟨1, 5, 0, -15074754⟩,
  ⟨1, 5, 1, -122061592⟩,
  ⟨1, 5, 2, -102969544⟩,
  ⟨1, 5, 3, -484916816⟩,
  ⟨1, 5, 4, -1407541696⟩,
  ⟨1, 5, 5, 1317491456⟩,
  ⟨1, 5, 6, -779040352⟩,
  ⟨1, 6, 0, 7987972⟩,
  ⟨1, 6, 1, -92318944⟩,
  ⟨1, 6, 2, -273665860⟩,
  ⟨1, 6, 3, -311426704⟩,
  ⟨1, 6, 4, 979787968⟩,
  ⟨1, 6, 5, -779040352⟩,
  ⟨1, 6, 6, -41984544⟩,
  ⟨1, 7, 0, 28308852⟩,
  ⟨2, 0, 0, -44138032⟩,
  ⟨2, 0, 1, -40500048⟩,
  ⟨2, 0, 2, 113185062⟩,
  ⟨2, 0, 3, 141806392⟩,
  ⟨2, 0, 4, -242670900⟩,
  ⟨2, 0, 5, -55487308⟩,
  ⟨2, 0, 6, 227565542⟩,
  ⟨2, 0, 7, 159222220⟩,
  ⟨2, 1, 0, -40500048⟩,
  ⟨2, 1, 1, 20386516⟩,
  ⟨2, 1, 2, 489541504⟩,
  ⟨2, 1, 3, -344140332⟩,
  ⟨2, 1, 4, -132743932⟩,
  ⟨2, 1, 5, -102969544⟩,
  ⟨2, 1, 6, -273665860⟩,
  ⟨2, 2, 0, 113185062⟩,
  ⟨2, 2, 1, 489541504⟩,
  ⟨2, 2, 2, -556091964⟩,
  ⟨2, 2, 3, -2160445528⟩,
  ⟨2, 2, 4, 869953278⟩,
  ⟨2, 2, 5, -23077188⟩,
  ⟨2, 3, 0, 141806392⟩,
  ⟨2, 3, 1, -344140332⟩,
  ⟨2, 3, 2, -2160445528⟩,
  ⟨2, 3, 3, 3693236988⟩,
  ⟨2, 3, 4, 1423607628⟩,
  ⟨2, 3, 5, -252117108⟩,
  ⟨2, 4, 0, -242670900⟩,
  ⟨2, 4, 1, -132743932⟩,
  ⟨2, 4, 2, 869953278⟩,
  ⟨2, 4, 3, 1423607628⟩,
  ⟨2, 4, 4, -2601084744⟩,
  ⟨2, 4, 5, 2412875568⟩,
  ⟨2, 5, 0, -55487308⟩,
  ⟨2, 5, 1, -102969544⟩,
  ⟨2, 5, 2, -23077188⟩,
  ⟨2, 5, 3, -252117108⟩,
  ⟨2, 5, 4, 2412875568⟩,
  ⟨2, 5, 5, -1906095120⟩,
  ⟨2, 6, 0, 227565542⟩,
  ⟨2, 6, 1, -273665860⟩,
  ⟨2, 7, 0, 159222220⟩,
  ⟨3, 0, 0, 49032656⟩,
  ⟨3, 0, 1, 63536280⟩,
  ⟨3, 0, 2, 141806392⟩,
  ⟨3, 0, 3, -625965074⟩,
  ⟨3, 0, 4, -258040884⟩,
  ⟨3, 0, 5, 277367256⟩,
  ⟨3, 0, 6, 154863836⟩,
  ⟨3, 0, 7, -30629806⟩,
  ⟨3, 1, 0, 63536280⟩,
  ⟨3, 1, 1, 244582312⟩,
  ⟨3, 1, 2, -344140332⟩,
  ⟨3, 1, 3, -1271282816⟩,
  ⟨3, 1, 4, 1651001092⟩,
  ⟨3, 1, 5, -484916816⟩,
  ⟨3, 1, 6, -311426704⟩,
  ⟨3, 2, 0, 141806392⟩,
  ⟨3, 2, 1, -344140332⟩,
  ⟨3, 2, 2, -2160445528⟩,
  ⟨3, 2, 3, 3693236988⟩,
  ⟨3, 2, 4, 1423607628⟩,
  ⟨3, 2, 5, -252117108⟩,
  ⟨3, 3, 0, -625965074⟩,
  ⟨3, 3, 1, -1271282816⟩,
  ⟨3, 3, 2, 3693236988⟩,
  ⟨3, 3, 3, 7653317040⟩,
  ⟨3, 3, 4, -9080329270⟩,
  ⟨3, 4, 0, -258040884⟩,
  ⟨3, 4, 1, 1651001092⟩,
  ⟨3, 4, 2, 1423607628⟩,
  ⟨3, 4, 3, -9080329270⟩,
  ⟨3, 4, 4, 3857022960⟩,
  ⟨3, 5, 0, 277367256⟩,
  ⟨3, 5, 1, -484916816⟩,
  ⟨3, 5, 2, -252117108⟩,
  ⟨3, 6, 0, 154863836⟩,
  ⟨3, 6, 1, -311426704⟩,
  ⟨3, 7, 0, -30629806⟩,
  ⟨4, 0, 0, 142080028⟩,
  ⟨4, 0, 1, 15784298⟩,
  ⟨4, 0, 2, -242670900⟩,
  ⟨4, 0, 3, -258040884⟩,
  ⟨4, 0, 4, 728833852⟩,
  ⟨4, 0, 5, 109982856⟩,
  ⟨4, 0, 6, -19175296⟩,
  ⟨4, 0, 7, -33427216⟩,
  ⟨4, 1, 0, 15784298⟩,
  ⟨4, 1, 1, -224034138⟩,
  ⟨4, 1, 2, -132743932⟩,
  ⟨4, 1, 3, 1651001092⟩,
  ⟨4, 1, 4, -2172668104⟩,
  ⟨4, 1, 5, -1407541696⟩,
  ⟨4, 1, 6, 979787968⟩,
  ⟨4, 2, 0, -242670900⟩,
  ⟨4, 2, 1, -132743932⟩,
  ⟨4, 2, 2, 869953278⟩,
  ⟨4, 2, 3, 1423607628⟩,
  ⟨4, 2, 4, -2601084744⟩,
  ⟨4, 2, 5, 2412875568⟩,
  ⟨4, 3, 0, -258040884⟩,
  ⟨4, 3, 1, 1651001092⟩,
  ⟨4, 3, 2, 1423607628⟩,
  ⟨4, 3, 3, -9080329270⟩,
  ⟨4, 3, 4, 3857022960⟩,
  ⟨4, 4, 0, 728833852⟩,
  ⟨4, 4, 1, -2172668104⟩,
  ⟨4, 4, 2, -2601084744⟩,
  ⟨4, 4, 3, 3857022960⟩,
  ⟨4, 5, 0, 109982856⟩,
  ⟨4, 5, 1, -1407541696⟩,
  ⟨4, 5, 2, 2412875568⟩,
  ⟨4, 6, 0, -19175296⟩,
  ⟨4, 6, 1, 979787968⟩,
  ⟨4, 7, 0, -33427216⟩,
  ⟨5, 0, 0, -40838766⟩,
  ⟨5, 0, 1, -15074754⟩,
  ⟨5, 0, 2, -55487308⟩,
  ⟨5, 0, 3, 277367256⟩,
  ⟨5, 0, 4, 109982856⟩,
  ⟨5, 0, 5, 94577788⟩,
  ⟨5, 0, 6, 483442816⟩,
  ⟨5, 0, 7, -137911064⟩,
  ⟨5, 1, 0, -15074754⟩,
  ⟨5, 1, 1, -122061592⟩,
  ⟨5, 1, 2, -102969544⟩,
  ⟨5, 1, 3, -484916816⟩,
  ⟨5, 1, 4, -1407541696⟩,
  ⟨5, 1, 5, 1317491456⟩,
  ⟨5, 1, 6, -779040352⟩,
  ⟨5, 2, 0, -55487308⟩,
  ⟨5, 2, 1, -102969544⟩,
  ⟨5, 2, 2, -23077188⟩,
  ⟨5, 2, 3, -252117108⟩,
  ⟨5, 2, 4, 2412875568⟩,
  ⟨5, 2, 5, -1906095120⟩,
  ⟨5, 3, 0, 277367256⟩,
  ⟨5, 3, 1, -484916816⟩,
  ⟨5, 3, 2, -252117108⟩,
  ⟨5, 4, 0, 109982856⟩,
  ⟨5, 4, 1, -1407541696⟩,
  ⟨5, 4, 2, 2412875568⟩,
  ⟨5, 5, 0, 94577788⟩,
  ⟨5, 5, 1, 1317491456⟩,
  ⟨5, 5, 2, -1906095120⟩,
  ⟨5, 6, 0, 483442816⟩,
  ⟨5, 6, 1, -779040352⟩,
  ⟨5, 7, 0, -137911064⟩,
  ⟨6, 0, 0, -82692480⟩,
  ⟨6, 0, 1, 7987972⟩,
  ⟨6, 0, 2, 227565542⟩,
  ⟨6, 0, 3, 154863836⟩,
  ⟨6, 0, 4, -19175296⟩,
  ⟨6, 0, 5, 483442816⟩,
  ⟨6, 0, 6, -176729392⟩,
  ⟨6, 0, 7, 50413152⟩,
  ⟨6, 1, 0, 7987972⟩,
  ⟨6, 1, 1, -92318944⟩,
  ⟨6, 1, 2, -273665860⟩,
  ⟨6, 1, 3, -311426704⟩,
  ⟨6, 1, 4, 979787968⟩,
  ⟨6, 1, 5, -779040352⟩,
  ⟨6, 1, 6, -41984544⟩,
  ⟨6, 2, 0, 227565542⟩,
  ⟨6, 2, 1, -273665860⟩,
  ⟨6, 3, 0, 154863836⟩,
  ⟨6, 3, 1, -311426704⟩,
  ⟨6, 4, 0, -19175296⟩,
  ⟨6, 4, 1, 979787968⟩,
  ⟨6, 5, 0, 483442816⟩,
  ⟨6, 5, 1, -779040352⟩,
  ⟨6, 6, 0, -176729392⟩,
  ⟨6, 6, 1, -41984544⟩,
  ⟨6, 7, 0, 50413152⟩,
  ⟨7, 0, 0, 96462556⟩,
  ⟨7, 0, 1, 28308852⟩,
  ⟨7, 0, 2, 159222220⟩,
  ⟨7, 0, 3, -30629806⟩,
  ⟨7, 0, 4, -33427216⟩,
  ⟨7, 0, 5, -137911064⟩,
  ⟨7, 0, 6, 50413152⟩,
  ⟨7, 0, 7, 94034080⟩,
  ⟨7, 1, 0, 28308852⟩,
  ⟨7, 2, 0, 159222220⟩,
  ⟨7, 3, 0, -30629806⟩,
  ⟨7, 4, 0, -33427216⟩,
  ⟨7, 5, 0, -137911064⟩,
  ⟨7, 6, 0, 50413152⟩,
  ⟨7, 7, 0, 94034080⟩
]



private theorem full_eq : normalizePoly fullTerms = symmetricTerms := by
  rfl

theorem evaluate_symmetric (u v t : ℝ) :
    evaluate symmetricTerms u v t = 12884901888 * s u v t := by
  rw [← full_eq, eval_normalize]
  simp only [fullTerms, eval_append, sym_eval_0, sym_eval_1, sym_eval_2, sym_eval_3,
    sym_eval_4, sym_eval_5, sym_eval_6, sym_eval_7, s, Fin.sum_univ_eight]
  ring

def expandedReduced : List Term :=
  scalePoly 13800 symmetricTerms ++
    scalePoly 600 (symmetricTerms.map diagonal) ++
    scalePoly 600 ((symmetricTerms.map diagonal).map yMove) ++
    scalePoly 600 ((symmetricTerms.map diagonal).map rotate) ++
    scalePoly 25 (symmetricTerms.map atOne) ++ [⟨0, 0, 0, 805306368⟩]

theorem evaluate_expanded (u v t : ℝ) :
    evaluate expandedReduced u v t = 7730941132800 * (r u v t + 1/9600) := by
  simp only [expandedReduced, eval_append, eval_scalePoly, eval_diagonal, eval_yMove,
    eval_rotate, eval_atOne, evaluate_symmetric, r]
  norm_num [evaluate, Term.eval] <;> ring


/-- Coefficients of the reduced polynomial, shifted by the strictness margin and cleared of denominators. -/

private theorem expanded_eq : normalizePoly expandedReduced = scalePoly 48 reducedPolynomial := by
  rfl

end Kissing4Arithmetic

open Kissing4Arithmetic in
theorem solution (u v t : ℝ) :
    Kissing4Arithmetic.evaluate Kissing4Arithmetic.reducedPolynomial u v t =
      161061273600 * (Kissing4Arithmetic.r u v t + 1 / 9600) := by
  have eq := evaluate_expanded u v t
  rw [← eval_normalize expandedReduced, expanded_eq, eval_scalePoly] at eq
  norm_num at eq
  linarith

#print axioms solution
