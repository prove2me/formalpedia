-- Prove2me | Theorems.hex_03.hex_0d.Thm_GlobalTheory_LFun_div_of_component
-- name    : GlobalTheory.LFun.div_of_component
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:22:03.085641+00:00
-- url     : https://prove2.me/theorems/030dd9e1-6af0-551b-86d9-440401f39297
-- title:
--   LFun: div of component
-- statement:
--   The LFun construction uses the div of component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEigenSysOfHeckeLin.lean#L17-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsEigenSysOfHeckeLin.lean#L17-L51

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU

theorem GlobalTheory.LFun.div_of_component {R K : Type} [CommRing R] [Field K] {n : ℕ} (π : R →+* K) (s : K → R)
    (hs : ∀ x, π (s x) = x) {ε : R} (hε : ∀ y, ε * y = s (π y)) {I : R → Prop} {O : Subring K}
    (hI : ∀ y, I y → π y ∈ O) (hI' : ∀ x ∈ O, I (s x)) {Λ : (Fin n → R) → Prop} (a : GL (Fin n) K)
    (hΛ : ∀ y, Λ y → ∀ i, ((a⁻¹).1 *ᵥ fun j => π (y j)) i ∈ O)
    (hΛ' : ∀ x : Fin n → K, (∀ i, x i ∈ O) → Λ fun i => s ((a.1 *ᵥ x) i))
    {M : Matrix (Fin n) (Fin n) R} {t : Fin n → R} {u : Fin n → K}
    (hM : M.map π = a.1 * Matrix.diagonal u * (a⁻¹).1)
    (hu : ∀ i, ∃ r ∈ O, u i = π (t i) * r) (hu' : ∀ i, ∃ r ∈ O, π (t i) = u i * r) :
    ∃ B : Matrix (Fin n) (Fin n) R,
      (∀ z, (∀ i, I (z i)) → Λ fun i => ε * B.mulVec z i) ∧
      (∀ y, Λ y → ∃ z, (∀ i, I (z i)) ∧ (fun i => ε * y i) = fun i => ε * B.mulVec z i) ∧
      (∀ y, Λ y → ∃ z : Fin n → R, (∀ i, I (z i)) ∧
        (fun i => ε * M.mulVec y i) = fun i => ε * B.mulVec (fun j => t j * z j) i) ∧
      (∀ z : Fin n → R, (∀ i, I (z i)) → ∃ y, Λ y ∧
        (fun i => ε * M.mulVec y i) = fun i => ε * B.mulVec (fun j => t j * z j) i) := by sorry
