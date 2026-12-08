-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.StdGoodAd.re_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:58.499491+00:00
-- url     : https://prove2.me/submissions/61b7e0bf-0fbd-4393-991d-1f56e92ea519

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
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
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [CommRing R]
theorem solution (e : ι ≃ κ) (g : GL ι R) :
    ((re R e g : GL κ R) : Matrix κ κ R) = (g : Matrix ι ι R).submatrix e.symm e.symm := by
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
  | (try unfold submatrix; try unfold e.symm; first | rfl | simp_all | ring | omega | grind | aesop)
