-- Prove2me | Theorems.hex_05.hex_22.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_IwaLevi_exists_unitary_iwasawa_leviOne_83ec05550bca
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_IwaLevi_exists_unitary_iwasawa_leviOne_83ec05550bca
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T08:05:17.61851+00:00
-- url     : https://prove2.me/theorems/0522688c-b6aa-598e-a251-3e8a46321e1d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  HCA Iwa Levi exists unitary iwasawa levi One 83ec05550bca: P2 M Global Theory Companion Theory Hypotheses  HCA Iwa Levi exists unitary iwasawa levi One
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  HCA Iwa Levi exists unitary iwasawa levi One 83ec05550bca construction uses the P2 M Global Theory Companion Theory Hypotheses  HCA Iwa Levi exists unitary iwasawa levi One 83ec05550bca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitaryIwasawaLeviOne.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitaryIwasawaLeviOne.lean#L12-L16

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_42.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockTriKeeps
import Definitions.hex_49.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitaryIwasawaLeviOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.IwaLevi

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_IwaLevi_exists_unitary_iwasawa_leviOne_83ec05550bca : ∀ {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
    (hW : IsIsoFlag ε j W) (hj : ∀ i, 1 ≤ j i), ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
      ∀ g ∈ mats (leviOne ε W), ∃ k ∈ maxCpt (mats (leviOne ε W)), ∃ s ∈ mats (leviOne ε W),
        g = k * s ∧ (Uᴴ * s * U).BlockTriangular id := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«HCA».«IwaLevi».«exists_unitary_iwasawa_leviOne» := P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_IwaLevi_exists_unitary_iwasawa_leviOne_83ec05550bca
