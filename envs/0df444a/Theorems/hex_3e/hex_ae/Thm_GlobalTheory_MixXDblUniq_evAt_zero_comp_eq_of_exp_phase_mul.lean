-- Prove2me | Theorems.hex_3e.hex_ae.Thm_GlobalTheory_MixXDblUniq_evAt_zero_comp_eq_of_exp_phase_mul
-- name    : GlobalTheory.MixXDblUniq.evAt_zero_comp_eq_of_exp_phase_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:08:41.95979+00:00
-- url     : https://prove2.me/theorems/3eaec070-7857-58eb-96b7-3d9cd318bd8b
-- title:
--   Mix XDbl Uniq: ev At zero comp eq of exp phase mul
-- statement:
--   The Mix XDbl Uniq construction uses the ev At zero comp eq of exp phase mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedX.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedX.lean#L56-L66

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLaw
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_44.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlaneStatement
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixXDblUniq
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {V V₁ : Type} [AddCommGroup V] [Module (AF F) V] [AddCommGroup V₁]
  [Module (AF F) V₁] {b : V → V → AF F} {b₁ : V₁ → V₁ → AF F} {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]

theorem GlobalTheory.MixXDblUniq.evAt_zero_comp_eq_of_exp_phase_mul (D : Darboux b κ) (D₁ : Darboux b₁ κ₁) (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (j : V₁ → V)
    (S : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ₁ → AF F) → ℂ))
    (hS : ∀ z, ∀ Φ ∈ schA F κ, S (D.rho ψ (j z) Φ) = D₁.rho ψ z (S Φ)) {Y : Type} (k : Y → V)
    (hI : ∀ y, ∀ Φ ∈ schA F κ, S (D.rho ψ (k y) Φ) = S Φ) (w : (κ → AF F) × (κ → AF F))
    (hw : ∃ y, ∃ z, (D₁.e z).1 = 0 ∧ ∀ φ : (κ → AF F) → ℂ, schr ψ w φ = D.rho ψ (k y) (D.rho ψ (j z) φ))
    (Φ : (κ → AF F) → ℂ) (hΦ : Φ ∈ schA F κ) :
    (ev0 κ₁ ∘ₗ S) (schr ψ w Φ) = (ev0 κ₁ ∘ₗ S) Φ := by sorry
