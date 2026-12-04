-- Prove2me | solution 1 for GlobalTheory.LevelSeries.oneAt_scalU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:11:34.400407+00:00
-- url     : https://prove2.me/submissions/1665312e-add5-48c9-8d30-f015fae24e4e

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_14.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralConjugateFlipScalarFiniteAdelic
import Theorems.hex_b0.hex_5a.Thm_GlobalTheory_LevelSeries_mt_scalU
import Theorems.hex_35.hex_ae.Thm_GlobalTheory_LevelSeries_scalar_sub_one_entry
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
open GlobalTheory GlobalTheory.LevelSeries
open GlobalTheory.IdemSupport
namespace GlobalTheory.LevelSeries
theorem _root_.solution {D : D7} (V : HSp D) {a : AE D} (ha : a * cA D a = 1) (l : ℕ)
    (h : ∀ (v : HeightOneSpectrum (𝓞 D.host.F)) (ε : AF D.host.F), IsPlaceIdem D v ε →
      ((l : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal → algebraMap (AF D.host.F) (AE D) ε * (a - 1) = 0) :
    OneAt V l (scalU V a ha) := by
  intro v ε hε hlv i j
  rw [mt_scalU]
  exact scalar_sub_one_entry (h v ε hε hlv) i j
end GlobalTheory.LevelSeries
