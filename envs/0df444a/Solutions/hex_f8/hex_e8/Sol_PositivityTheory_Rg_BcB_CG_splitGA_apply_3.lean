-- Prove2me | solution 3 for PositivityTheory.Rg.BcB.CG.splitGA_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:23:40.613814+00:00
-- url     : https://prove2.me/submissions/6783e0ca-aa9b-4a68-a9ed-fe23c297cfe1

import Definitions.hex_ee.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_EntZero
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E
open PositivityTheory.RgTw (G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (n : ℕ) (p : (InfinitePlace E → G n) × GL (Fin n) (Af E)) :
    splitGA n p = infP n p.1 * finGL E n p.2 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold splitGA; try unfold infP; try unfold finGL; first | rfl | simp_all | ring | omega | grind | aesop)
