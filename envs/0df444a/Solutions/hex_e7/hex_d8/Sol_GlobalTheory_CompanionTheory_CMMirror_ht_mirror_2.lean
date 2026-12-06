-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.ht_mirror
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:45:19.226579+00:00
-- url     : https://prove2.me/submissions/bad1107c-1fba-4c58-aaeb-fd281e931350

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_9c.hex_40.Thm_GlobalTheory_CompanionTheory_CMMirror_det_eq_bdet_mul
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_val
import Theorems.hex_df.hex_31.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CMMirror
open Matrix PositivityTheory.RgEis
open scoped NumberField.AdeleRing
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
variable {E R : Type} [Field E] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.CompanionTheory.CMMirror
theorem _root_.solution (A : Ad E R) (hA : A.GoodL) (hB : BdetLaw) (hE : ExtLaw) [T2Space (GL ι R)] (i : ι) (p : GL ι R)
    (hp : p ∈ stab R ({i}ᶜ : Set ι)) : A.htGL {i}ᶜ p - A.htGL Set.univ p = - A.lg (bdet {i} p) := by
  rw [htGL_val A hA hB hE _ p hp, htGL_univ A hA hB hE, det_eq_bdet_mul _ p hp, hA.lgmul, compl_compl]
  ring
end GlobalTheory.CompanionTheory.CMMirror
