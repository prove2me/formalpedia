-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.AfBox.isOpen_offS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:03:54.764275+00:00
-- url     : https://prove2.me/submissions/f2a3a53d-06a0-4355-8fba-5bc0bb951a87

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_51.hex_f2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProduct
import Theorems.hex_56.hex_b5.Thm_GlobalTheory_CompanionTheory_SW_AfBox_isOpen_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.AfBox
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.AfBox
theorem _root_.solution (ι : Type) [Finite ι] (S : Finset (HeightOneSpectrum (𝓞 F))) :
    IsOpen (offS (F := F) ι S : Set (ι → Af F)) := by
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have ho : IsOpen (Set.pi Set.univ fun _ : ι => {x : Af F | ∀ v, x v ∈ v.adicCompletionIntegers F}) :=
    isOpen_set_pi Set.finite_univ fun _ _ => isOpen_integral
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · intro i _ v
    exact zero_mem (v.adicCompletionIntegers F)
  · intro x hx v _ i
    exact hx i (Set.mem_univ i) v
end GlobalTheory.CompanionTheory.SW.AfBox
