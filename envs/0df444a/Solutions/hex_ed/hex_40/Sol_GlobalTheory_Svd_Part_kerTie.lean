-- Prove2me | solution 1 for GlobalTheory.Svd.Part.kerTie
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T18:21:28.684879+00:00
-- url     : https://prove2.me/submissions/37adb925-a0d6-44c4-8f64-dd40dd08038a

import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HasPartAnd
import Theorems.hex_9b.hex_5a.Thm_GlobalTheory_Mem_Col2_TC_kerEntTied_true
import Theorems.hex_16.hex_7b.Thm_GlobalTheory_Mem_Col2_StdModel_stdKer_iff

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Forms
open GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2
open GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Svd

private theorem errorGenerators (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B)
    (w : ColW B f T) (Z : w.Lt) (col : ColT w Z) :
    (Formalism.L2.Herm.toErrXS col.full.1).piG = w.px.piG ∧
      (Formalism.L2.Herm.toErrXS col.full.1).piT = w.px.piT := by
  have hCols : col.full.1.cols = col.C.herm := col.full.2
  constructor
  · show (col.full.1.cols.levelZeroCompatibility (w.D Z).u₀).piG = _
    rw [hCols, ← col.C.piG]
    exact (col.std _).gl.piG
  · funext u
    show (col.full.1.cols.atT u).piU = _
    rw [hCols, ← col.C.piU u]
    exact (col.std u).piU

set_option maxHeartbeats 1000000 in
theorem solution : ∀ (B : GlobalTheory.Mem.Base) (f : Fr B.toPre) (T : TwDat B)
    (w : ColW B f T) (Z : w.Lt) (O : Obj (w.D Z)),
    Part w Z (ofObj O) → O.ex.tw = w.tw Z ∧ O.ex.errX.piG = w.px.piG ∧
      O.ex.errX.piT = w.px.piT ∧ TC.QpIs w.I O.X.Qp ∧
      ∃ t : KerEntTied O.ex, TC.StdKer w.I w.l Z t ∧ t.Adapted ∧ t.TopPinned := by
  intro B f T w Z O part
  obtain ⟨L, gatT, Gx, Gy, Kc, X, cX, ex⟩ := O
  obtain ⟨lev, th, th_io, cmp, lat, tw, ker, ep_def, ep_tie, kapI_def, fills_all,
    nu_unserved, idx, kap_def, lam_def, kapR_def, errX, err, nch, nch_tie, xd, p0,
    rationalRoots_def, amb, amb0, fdef, duStar_def, Dstar_def, gauge, gauge_def⟩ := ex
  obtain ⟨_, col, hErr, _, _, qp, _, hKer, kt⟩ := part
  dsimp only [ofObj, extraObj] at hErr hKer qp kt
  cases hKer
  subst hErr
  obtain ⟨hPiG, hPiT⟩ := errorGenerators B f T w Z col
  refine ⟨rfl, hPiG, hPiT, qp, ?_⟩
  refine Exists.imp
    (p := fun t => TC.StdKerTie w.I w.l Z t ∧ t.O = kt.O ∧ t.Adapted ∧ t.TopPinned)
    (fun t ⟨hStd, _, hAdapted, hTop⟩ =>
      ⟨(StdModel.stdKer_iff w.I w.l Z t).2 hStd, hAdapted, hTop⟩) ?_
  exact GlobalTheory.Mem.Col2.TC.kerEntTied_true w.I w.ok w.pins w.l Z
    _ _ _ _ _ _ _ _ kt.O kt.E qp kt.std kt.unf kt.ok (by exact kt.served)
