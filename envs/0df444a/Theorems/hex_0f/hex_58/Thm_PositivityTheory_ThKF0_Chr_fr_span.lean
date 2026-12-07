-- Prove2me | Theorems.hex_0f.hex_58.Thm_PositivityTheory_ThKF0_Chr_fr_span
-- name    : PositivityTheory.ThKF0.Chr.fr_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:15.854725+00:00
-- url     : https://prove2.me/theorems/0f587bf4-be8a-54c9-bbca-17333909ca70
-- title:
--   Chr: fr span
-- statement:
--   The Chr construction uses the fr span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetNeHerm.lean#L24-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/DetNeHerm.lean#L24-L40

import Definitions.hex_fe.hex_4b.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_FrOfFrame
import Definitions.hex_d2.hex_99.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetConjMulVec
import Definitions.hex_e8.hex_da.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ExistsDoubledUnitaryBlock
import Definitions.hex_6e.hex_84.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelInt
import Definitions.hex_09.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_ExistsAdaptedIndexHermitian
import Definitions.hex_bc.hex_5d.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneAd
import Definitions.hex_70.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_DoubledUnitaryCharacterTrivialOfSiegel
import Definitions.hex_94.hex_7e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetNeHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}

theorem PositivityTheory.ThKF0.Chr.fr_span {R : Type} [CommRing R] {K : Type} [CommRing K] [Algebra R K] {c : K →ₐ[R] K} {β β₁ γ : Type} [Fintype β]
    [DecidableEq β] [Fintype β₁] [DecidableEq β₁] {J : Matrix β β K} {J₁ : Matrix β₁ β₁ K} {H} {ι : Matrix β β₁ K} {x y : β → K} {π ρ}
    (h : Fr c J J₁ H ι (fromCols (replicateCol Unit x) (replicateCol Unit y)) π ρ) :
    (∀ u : Matrix β γ K, ∃ (z : Matrix β₁ γ K) (a b : γ → K), u = ι * z + vecMulVec x a + vecMulVec y b) ∧ ∀ b : γ → K, vecMulVec y b = 0 → b = 0 := by sorry
