-- Prove2me | Theorems.hex_22.hex_2a.Thm_GlobalTheory_GaugeTransport_exists_unitary_equiv
-- name    : GlobalTheory.GaugeTransport.exists_unitary_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:11:36.172948+00:00
-- url     : https://prove2.me/theorems/222a7bed-ffae-56e7-b987-efdd36b3626d
-- title:
--   Gauge Transport: exists unitary equiv
-- statement:
--   The Gauge Transport construction uses the exists unitary equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L45-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GaugeVolumeEqOfSemilinearIsometryGenus.lean#L45-L92

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_11.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MuGPreimageConj
import Definitions.hex_4a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsClosedEmbeddingOfCongruenceSubgroupsConj
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameOfHasSignature
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_f2.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeVolumeEqOfSemilinearIsometryGenus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped TensorProduct NNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeTransport
variable {R R' : Type} [CommRing R] [CommRing R'] {n m : ℕ}

theorem GlobalTheory.GaugeTransport.exists_unitary_equiv (ρ : R' ≃+* R) (σ' : R' →+* R') (σ : R →+* R) (hρ : ∀ x, ρ (σ' x) = σ (ρ x))
    (J' : Matrix (Fin m) (Fin m) R') (J : Matrix (Fin n) (Fin n) R)
    (A : Matrix (Fin n) (Fin m) R) (A' : Matrix (Fin m) (Fin n) R)
    (h1 : A * A' = 1) (h2 : A' * A = 1) (hJ : Formalism.UG.cT σ A * J * A = J'.map ρ) :
    ∃ T : Formalism.UG.UJ σ' J' ≃* Formalism.UG.UJ σ J, ∀ g,
      ((T g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
        A * ((g : GL (Fin m) R') : Matrix (Fin m) (Fin m) R').map ρ * A' := by sorry
