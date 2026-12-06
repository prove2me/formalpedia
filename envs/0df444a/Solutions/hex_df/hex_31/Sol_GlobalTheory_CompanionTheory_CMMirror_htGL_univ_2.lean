-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CMMirror.htGL_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:43:55.665426+00:00
-- url     : https://prove2.me/submissions/3b5fe555-6eb1-43c2-8fc4-c7703cbc40a2

import Mathlib
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_bc.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierMirabolic
import Theorems.hex_d0.hex_4a.Thm_GlobalTheory_CompanionTheory_CMMirror_htGL_val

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
theorem _root_.solution (A : Ad E R) (hA : A.GoodL) (hB : BdetLaw) (hE : ExtLaw) [T2Space (GL ι R)] (p : GL ι R) :
    A.htGL Set.univ p = A.lg (Matrix.GeneralLinearGroup.det p) := by
  have hp : p ∈ stab R (Set.univ : Set ι) := fun r hr => absurd (Set.mem_univ r) hr
  rw [htGL_val A hA hB hE _ p hp, (hB E R A hA ι Set.univ).2.2.2.2.2 p]
end GlobalTheory.CompanionTheory.CMMirror
