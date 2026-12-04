-- Prove2me | solution 1 for GlobalTheory.DownLift.GenFinite.dropPl_insert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:33.343482+00:00
-- url     : https://prove2.me/submissions/4611cdd0-d021-45ad-9e2f-b8128af9ae1f

import Mathlib
import Definitions.hex_36.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisOAdd
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenFinite
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.DownLift.GenFinite
theorem _root_.solution [DecidableEq (HeightOneSpectrum (𝓞 D.host.F))] {s : Finset (HeightOneSpectrum (𝓞 D.host.F))}
    {v : HeightOneSpectrum (𝓞 D.host.F)} (hv : v ∉ s) : dropPl (insert v s) v = s := by
  unfold dropPl
  convert Finset.erase_insert hv
end GlobalTheory.DownLift.GenFinite
