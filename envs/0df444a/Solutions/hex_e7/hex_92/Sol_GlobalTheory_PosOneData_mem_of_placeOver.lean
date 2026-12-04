-- Prove2me | solution 1 for GlobalTheory.PosOneData.mem_of_placeOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:54:49.340367+00:00
-- url     : https://prove2.me/submissions/4926751f-c5f1-4bf0-958b-05e489a31ec0

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_15.hex_2e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GSplit
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_56.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsNormEqOfNcardPlacesOver
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_23.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyBesselPeriodPositionOneData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PosOneData
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
variable {D : D7}
open Formalism.L2.Col Formalism.L2.NTheta GlobalTheory.IdemModTwo
namespace GlobalTheory.PosOneData
theorem _root_.solution {e : AE D} {P : HeightOneSpectrum (𝓞 D.host.E)} (he : IsIdemAt e P) {𝔭 : Ideal (𝓞 D.host.K)}
    (h : PlaceOver D e 𝔭) : ∀ x ∈ 𝔭, algebraMap _ (𝓞 D.host.E) x ∈ P.asIdeal := fun x hx => by
  by_cases h0 : x = 0
  · rw [h0, map_zero]; exact zero_mem _
  · exact (he.2 _ (h x hx h0).1).2 (h x hx h0).2
end GlobalTheory.PosOneData
