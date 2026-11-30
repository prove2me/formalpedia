-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd.isOpen_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:40:52.643641+00:00
-- url     : https://prove2.me/submissions/34655e5c-b398-4118-be34-ab49d345013a

import Mathlib
import Definitions.hex_a9.hex_d1.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__RegularHypothesesAndConclusion_0659ccbe52365dd5
import Definitions.hex_0c.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HasAffineChartId
import Definitions.hex_70.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreeHom
import Definitions.hex_93.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShearIsoActionProjectionStatement
import Definitions.hex_64.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOrbitSelfStatement
import Definitions.hex_47.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitTransStatement
import Definitions.hex_0e.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteSetBasicOpenAffineStatement
import Definitions.hex_70.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFlatLocallyFreeAffineStatement
import Definitions.hex_98.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FiniteFreePullbackAffineStatement
import Definitions.hex_b8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PullbackRestrictOpenStatement
import Definitions.hex_fa.hex_64.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormNotMemPrimeIffStatement
import Definitions.hex_a2.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BasicOpenNormFibreIffStatement
import Definitions.hex_1f.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_OrbitAffineNeighbourhood
import Theorems.hex_29.hex_00.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_mem_orbit_iff
import Theorems.hex_2b.hex_79.Thm_GlobalTheory_CompanionTheory_FreeQuotProof_Nbhd_isFinite_snd
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.FreeQuot
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FreeQuotProof GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
variable {S : Scheme.{0}} (G X : Over S) [GrpObj G] [ModObj G X]
variable {G X}
namespace GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
theorem _root_.solution (hG : IsFiniteLocallyFree G.hom) (O : X.left.Opens) :
    IsOpen {y : X.left | orbit G X y ⊆ O} := by
  have := isFinite_snd (X := X) hG
  have hc : IsClosed ((snd G X).left '' ((γ[G, X] : G ⊗ X ⟶ X).left ⁻¹' (O : Set X.left)ᶜ)) :=
    (snd G X).left.isClosedMap _ (O.isOpen.isClosed_compl.preimage (γ[G, X] : G ⊗ X ⟶ X).left.continuous)
  convert hc.isOpen_compl using 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, Set.mem_preimage, not_exists, not_and]
  constructor
  · intro h z hz hy
    exact hz (h ((mem_orbit_iff G X).2 ⟨z, hy, rfl⟩))
  · intro h w hw
    obtain ⟨z, hz, rfl⟩ := (mem_orbit_iff G X).1 hw
    by_contra hn
    exact h z hn hz
end GlobalTheory.CompanionTheory.FreeQuotProof.Nbhd
