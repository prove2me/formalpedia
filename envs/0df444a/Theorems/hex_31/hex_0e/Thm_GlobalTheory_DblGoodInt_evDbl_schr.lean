-- Prove2me | Theorems.hex_31.hex_0e.Thm_GlobalTheory_DblGoodInt_evDbl_schr
-- name    : GlobalTheory.DblGoodInt.evDbl_schr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:28.185421+00:00
-- url     : https://prove2.me/theorems/310ebd90-3215-5c83-ae8d-dfe51dd91fb2
-- title:
--   Dbl Good Int: ev Dbl schr
-- statement:
--   The Dbl Good Int construction uses the ev Dbl schr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectivePairedModels.lean#L115-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilEigenBijectivePairedModels.lean#L115-L158

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_7c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapPartRightEquivariant
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_25.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationGoodModelsIntertwineStatement
import Definitions.hex_c8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameConjMapStatement
import Definitions.hex_bd.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartRightStatement
import Definitions.hex_6f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TamePartLeftStatement
import Definitions.hex_31.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartzStatement
import Definitions.hex_df.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairStatement
import Definitions.hex_2a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierRightIsometryL2Statement
import Definitions.hex_d7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierLeftIsometryL2Statement
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationAutomorphismCommutesSchwartzStatement
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenBijectivePairedModels
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open GlobalTheory.DoublingEv
open scoped Matrix ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DblGoodInt
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.DblGoodInt.evDbl_schr (ψ : AddChar (AF F) ℂ) (hψ : ∀ x, ‖ψ x‖ = 1) {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]
    (T : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ₁ → AF F) → ℂ)) (A₁ B₁ A₂ B₂ : κ → AF F) (a₁ b₁ a₂ b₂ : κ₁ → AF F)
    (h1 : ∀ Φ ∈ schA F κ, T (schr ψ (A₁, B₁) Φ) = schr ψ (a₁, b₁) (T Φ))
    (h2 : ∀ Φ ∈ schA F κ, T (schr ψ (A₂, B₂) Φ) = schr ψ (a₂, b₂) (T Φ))
    (h3 : ∀ φ ∈ schA F (κ ⊕ κ), partR (conjMap T) φ ∈ schA F (κ ⊕ κ₁)) :
    ∀ φ ∈ schA F (κ ⊕ κ), evDbl T (schr ψ (Sum.elim A₁ A₂, Sum.elim B₁ (-B₂)) φ) =
      schr ψ (Sum.elim a₁ a₂, Sum.elim b₁ (-b₂)) (evDbl T φ) := by sorry
