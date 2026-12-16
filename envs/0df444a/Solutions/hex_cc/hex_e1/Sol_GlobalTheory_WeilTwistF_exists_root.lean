-- Prove2me | solution 1 for GlobalTheory.WeilTwistF.exists_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:24.571487+00:00
-- url     : https://prove2.me/submissions/0a8beec0-b2a9-4064-b349-14a2aafe2700

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinitePartPreservesFormDetNormOne
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_c8.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryAdelicCharOfHeckeChar
import Definitions.hex_96.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralHilbert90FiniteIdelesTrivialWhereTrivial
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTwistByHeckeCharactersTrivialBase
import Theorems.hex_dd.hex_99.Thm_GlobalTheory_WeilTwistF_conjE_ne
import Theorems.hex_2b.hex_0a.Thm_GlobalTheory_WeilTwistF_det_norm
import Theorems.hex_73.hex_c8.Thm_GlobalTheory_AdLat_hilbert90_adeleRing_tensor_quadratic
import Theorems.hex_79.hex_92.Thm_GlobalTheory_Published_Landherr_det_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilTwistF
open MeasureTheory
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.WeilTwistF
theorem _root_.solution (hcm : IsCMExt F E σ) (hJ : J.det ≠ 0) (g : GAF σ J) : ∃ x, IsRootF σ J g x :=
  GlobalTheory.AdLat.hilbert90_adeleRing_tensor_quadratic F E (conjE hcm) hcm.2.2.1 (conjE_ne hcm) _ (det_norm hJ g)
end GlobalTheory.WeilTwistF
