-- Prove2me | Theorems.hex_12.hex_5c.Thm_GlobalTheory_ArchUnitaryUnimod_isUnimodularLC_of_artinian
-- name    : GlobalTheory.ArchUnitaryUnimod.isUnimodularLC_of_artinian
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:25:59.77368+00:00
-- url     : https://prove2.me/theorems/125c69a7-029e-53ce-8558-aaac19ae01ad
-- title:
--   Arch Unitary Unimod: is Unimodular LC of artinian
-- statement:
--   The Arch Unitary Unimod construction uses the is Unimodular LC of artinian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ArchimedeanUnitaryGroupStabilisersUnimodular.lean#L418-L491
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ArchimedeanUnitaryGroupStabilisersUnimodular.lean#L418-L491

import Mathlib
import Definitions.hex_0a.hex_66.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_AdelicUnitaryHaarMeasure
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicUnimod
  GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryHaarMeasure
open Formalism.UG (UJ cT cT_mul)
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.ArchUnitaryUnimod
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]

theorem GlobalTheory.ArchUnitaryUnimod.isUnimodularLC_of_artinian [LocallyCompactSpace R] [SecondCountableTopology R] [T2Space R]
    [IsArtinianRing R] (hss : ∀ x, σ (σ x) = x) {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ)
    {M : ℕ} {J : Matrix (Fin M) (Fin M) E} (hJ : IsHermND σ J) : IsUnimodularLC (HA R σ J) := by sorry
