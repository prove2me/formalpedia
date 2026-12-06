-- Prove2me | solution 1 for GlobalTheory.FlipRun.sand_liftT_tensT
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:04:07.682898+00:00
-- url     : https://prove2.me/submissions/d73df6c9-f8fe-45b2-8b91-15b2b327cc6a

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
import Theorems.hex_89.hex_df.Thm_GlobalTheory_FlipRun_liftT_sum
import Theorems.hex_27.hex_09.Thm_GlobalTheory_FunObj_liftT_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
variable (W : G.Weil) (M : Vol G)
theorem solution {X Y : Node} (p : Path T X Y) (τi : PolT G p →₀ ℂ) (τf : TotT G p) (F : Fn G X) :
    liftT W M p (tensT W τi τf) F = τi.sum fun P c => τf.sum fun d c' =>
      (c * c') • liftP W M p (Path.Fam.zip (fun a (f : Sch G a) Q => W.fock a.pair f Q) d P) F := by
  unfold tensT
  simp only [Finsupp.sum, liftT_sum, liftT_single]
