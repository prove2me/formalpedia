-- Prove2me | Theorems.hex_3d.hex_67.Thm_GlobalTheory_WittIntegral_exists_unitary
-- name    : GlobalTheory.WittIntegral.exists_unitary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:26:57.218014+00:00
-- url     : https://prove2.me/theorems/3d675cb9-7155-5c1b-9cc2-d1213fa9960d
-- title:
--   Witt Integral: exists unitary
-- statement:
--   The Witt Integral construction uses the exists unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralWittTheoremAlmostAllPlaces.lean#L54-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralWittTheoremAlmostAllPlaces.lean#L54-L141

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_ac.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DisjointSpanPerpLat
import Definitions.hex_89.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.WittIntegral

theorem GlobalTheory.WittIntegral.exists_unitary {A : Type} [CommRing A] {M : ℕ} (s : A →+* A) (hs : ∀ z, s (s z) = z)
    (O : Subring A) (hO : ∀ z ∈ O, s z ∈ O) (J : Matrix (Fin M) (Fin M) A)
    (hJ : ∀ i j, s (J j i) = J i j) (hJO : ∀ i j, J i j ∈ O) (x y : Fin M → A)
    (hx : ∀ i, x i ∈ O) (hy : ∀ i, y i ∈ O) (β : A) (hxx : Formalism.UG.hform s J x x = β)
    (hyy : Formalism.UG.hform s J y y = β) (u : A) (huO : u ∈ O) (hu : s u * u = 1) (c : A) (hcO : c ∈ O)
    (hc : (β - s u * Formalism.UG.hform s J y x) * c = 1) :
    ∃ g : GL (Fin M) A, g ∈ Formalism.UG.UJ s J ∧ (g : Matrix (Fin M) (Fin M) A).mulVec x = y ∧
      (∀ i j, (g : Matrix (Fin M) (Fin M) A) i j ∈ O) ∧
      ∀ i j, ((g⁻¹ : GL (Fin M) A) : Matrix (Fin M) (Fin M) A) i j ∈ O := by sorry
