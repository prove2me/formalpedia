-- Prove2me | Theorems.hex_29.hex_a5.Thm_GlobalTheory_LieTensor_leviTensor_all
-- name    : GlobalTheory.LieTensor.leviTensor_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:08:32.806101+00:00
-- url     : https://prove2.me/theorems/29a53c18-4c98-5fae-a882-742e3afacc3e
-- title:
--   Lie Tensor: levi Tensor all
-- statement:
--   The Lie Tensor construction uses the levi Tensor all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieDerivativeInducedTensorForms.lean#L183-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LieDerivativeInducedTensorForms.lean#L183-L201

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_6c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDSingleLeviEmbEqZero
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.LieTensor
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.LieTensor.leviTensor_all {c N : ℕ} {n : Fin c → ℕ} (e : (Σ i, Fin (n i)) ≃ Fin N) (π : ∀ i, CuspSub E (n i))
    (ψ : Sm E N) (h1 : ∀ u ∈ unipRad (Ad E) e, ∀ g, ψ.1 (u * g) = ψ.1 g)
    (h2 : ∀ w ∈ Submodule.span ℂ (Set.range fun k => cptRep E N k ψ),
      (fun m => w.1 (leviEmb (Ad E) e m)) ∈ tensorForms π)
    (h3 : ψ ∈ finVec (cptRep E N)) (Y : Matrix (Fin N) (Fin N) (Cinf E)) : LeviTensor e π ψ Y := by sorry
