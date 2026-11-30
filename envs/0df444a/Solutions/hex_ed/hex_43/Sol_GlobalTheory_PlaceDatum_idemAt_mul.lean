-- Prove2me | solution 1 for GlobalTheory.PlaceDatum.idemAt_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:40:56.992254+00:00
-- url     : https://prove2.me/submissions/cc3d6396-74f7-41b3-9e92-c65533e3bb49

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_e3.hex_54.Def_Formalism_LocalToGlobal_IndefiniteReal_IndefiniteWeightData
import Definitions.hex_3d.hex_d2.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeTupleStatement
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ThetaAtEqSumHeisOfFourierSum
import Definitions.hex_c6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ScaledMatrixMemRationalLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Theorems.hex_85.hex_7b.Thm_GlobalTheory_PlaceDatum_placeIdem_eq
import Theorems.hex_a9.hex_d8.Thm_GlobalTheory_PlaceDatum_placeIdem_mul
import Theorems.hex_9d.hex_54.Thm_GlobalTheory_PlaceDatum_idempotent_eq_of_orthogonal_decomp
import Theorems.hex_42.hex_4c.Thm_GlobalTheory_PlaceDatum_idempotent_mul_eq_zero_of_orthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.PlaceDatum
open GlobalTheory.PlaceModel
variable {D : D7}
namespace GlobalTheory.PlaceDatum
theorem _root_.solution {a b : AE D} {i j : Formalism.L2.DIV.Pl D.host.E} (ha : Formalism.L2.NTheta.IsIdemAt a i)
    (hb : Formalism.L2.NTheta.IsIdemAt b j) (h1 : a * cA D b = 0) (h2 : b * cA D a = 0) (hji : j ≠ i) : a * b = 0 := by
  obtain ⟨⟨a1, a2, v, ε, hε, a3⟩, a4⟩ := ha
  obtain ⟨⟨b1, b2, v', ε', hε', b3⟩, b4⟩ := hb
  by_cases hv : v = v'
  · rw [← hv] at hε'
    have : a = b := idempotent_eq_of_orthogonal_decomp a1 a2 b1 b2 (a3.trans (placeIdem_eq hε hε' ▸ b3.symm)) h1 h2
    refine absurd (HeightOneSpectrum.ext (Ideal.ext fun x => ?_)) hji
    by_cases hx : x = 0
    · rw [hx]; exact iff_of_true (zero_mem _) (zero_mem _)
    · rw [a4 x hx, b4 x hx, this]
  · refine idempotent_mul_eq_zero_of_orthogonal a1 a2 b1 b2 ?_
    rw [a3, b3, ← RingHom.map_mul, placeIdem_mul hε hε' hv, RingHom.map_zero]
end GlobalTheory.PlaceDatum
