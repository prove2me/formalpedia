-- Prove2me | solution 3 for GlobalTheory.TopInv.mem_intS
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:08.654422+00:00
-- url     : https://prove2.me/submissions/64f18be2-8e9f-4e3f-82ad-93e3109d9aa3

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {E K : Type} [Field E] [NumberField E] [Field K]
theorem solution {P : HeightOneSpectrum (𝓞 E)} {a : E} : a ∈ intS P ↔ IntAt P a := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold intS; try unfold IntAt; first | tauto | simp_all | grind | aesop)
