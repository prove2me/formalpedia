-- Prove2me | Theorems.hex_29.hex_4f.Thm_GlobalTheory_WeilUnitaryTransportF_isUnitaryOn_transportF
-- name    : GlobalTheory.WeilUnitaryTransportF.isUnitaryOn_transportF
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:48:55.932548+00:00
-- url     : https://prove2.me/theorems/294fc054-f80e-527c-ab89-5b4456feca46
-- title:
--   Weil Unitary Transport F: is Unitary On transport F
-- statement:
--   The Weil Unitary Transport F construction uses the is Unitary On transport F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitaryOnWeilDatumTransportAdelicSchwartz.lean#L20-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitaryOnWeilDatumTransportAdelicSchwartz.lean#L20-L53

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLintegralSqEqMulSetLIntegralThetaTransformStatement
import Definitions.hex_5b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPairPartnerCmExtensionStatement
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariantCmStatement
import Definitions.hex_3b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformAdelicSchwartzHasFiniteLevelCMStatement
import Definitions.hex_aa.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformSchwartzCmStatement
import Definitions.hex_74.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformArchimedeanCmStatement
import Definitions.hex_f7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordsTransferHaarFundamentalDomainCmStatement
import Definitions.hex_ab.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainRationalMatricesTowerStatement
import Definitions.hex_f6.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitaryOnWeilDatumTransportAdelicSchwartz
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
noncomputable section
open GlobalTheory GlobalTheory.WeilUnitaryTransportF

theorem GlobalTheory.WeilUnitaryTransportF.isUnitaryOn_transportF : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E),
    B.IsGood σ → ∀ (nS nT : ℕ) (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ →
      ∀ (χS χT : (AF F ⊗[F] E)ˣ →* Circle), Formalism.IndefR.DatumF.IsHeckeCharF χS → Formalism.IndefR.DatumF.IsHeckeCharF χT →
        Formalism.IndefR.DatumF.ResEtaF χS nS → Formalism.IndefR.DatumF.ResEtaF χT nT →
        ∀ ω : Formalism.IndefR.DatumF.GAF σ JS × Formalism.IndefR.DatumF.GAF σ JT →* Module.End ℂ (Formalism.IndefR.DatumF.WOF F E nS nT → ℂ),
        Formalism.IndefR.DatumF.IsWeilDatumOF σ JS JT (fun w : InfinitePlace F => (B.emb w).1) ξ₀ B.ψ χS χT ω →
        ∀ (JA : Matrix (Fin nT) (Fin nT) E) (JB : Matrix (Fin nS) (Fin nS) E) (ξ : AF F ⊗[F] E), JA = JTᵀ →
          ξ • incM F JB = incM F (ξ₀ • JS⁻¹) →
          ∀ (κ : Type) [Fintype κ] (co : Darboux (symp (cA σ) ξ (incM F JA) (incM F JB)) κ),
            (∀ x : Matrix (Fin nT) (Fin nS) E, ∃ y z : κ → F,
              co.e (incM F x) = (fun i => algebraMap F (AF F) (y i), fun i => algebraMap F (AF F) (z i))) →
            ∀ om : UG (cA σ) (incM F JA) × UG (cA σ) (incM F JB) →* Module.End ℂ ((κ → AF F) → ℂ),
              GlobalTheory.WeilSchrodinger.IsTransportF σ B.ψ co ω om → IsUnitaryOn (adeleClass F) om := by sorry
