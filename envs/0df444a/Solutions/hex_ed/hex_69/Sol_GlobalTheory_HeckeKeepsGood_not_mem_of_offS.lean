-- Prove2me | solution 1 for GlobalTheory.HeckeKeepsGood.not_mem_of_offS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:20:41.866338+00:00
-- url     : https://prove2.me/submissions/8ff842ea-2cc6-4bd7-9c00-b46b1719c632

import Mathlib
import Definitions.hex_69.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupIInfEigenspaceEqTop
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_fe.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IdemOfIsPrimeIdem
import Definitions.hex_65.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalOperatorCommuteLevelFiniteGroup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeKeepsGood
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.GoodReductionModelReading
variable {D : D7}
namespace GlobalTheory.HeckeKeepsGood
theorem _root_.solution {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} (hSb : IsBadSet D Sb)
    {P : HeightOneSpectrum (𝓞 D.host.E)} (hP : OffS D Sb P) :
    ((D.host.g 0 * D.host.g 1 : ℕ) : 𝓞 D.host.E) ∉ P.asIdeal := by
  intro h
  have h1 : P.under (𝓞 D.host.F) ∈ Sb := (hSb _).2 (by
    show algebraMap (𝓞 D.host.F) (𝓞 D.host.E) _ ∈ P.asIdeal
    rwa [map_natCast])
  obtain ⟨x, hx, hy⟩ := hP _ h1
  exact hy (algebraMap (𝓞 D.host.F) (𝓞 D.host.E) x) rfl hx
end GlobalTheory.HeckeKeepsGood
