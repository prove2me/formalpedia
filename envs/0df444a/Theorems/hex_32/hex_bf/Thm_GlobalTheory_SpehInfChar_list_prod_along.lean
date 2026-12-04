-- Prove2me | Theorems.hex_32.hex_bf.Thm_GlobalTheory_SpehInfChar_list_prod_along
-- name    : GlobalTheory.SpehInfChar.list_prod_along
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:41:18.669516+00:00
-- url     : https://prove2.me/theorems/32bfceb0-152a-5a42-b3ac-5a58e368b430
-- title:
--   Speh Inf Char: list prod along
-- statement:
--   The Speh Inf Char construction uses the list prod along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DiscreteSpectrumOfResidual.lean#L110-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DiscreteSpectrumOfResidual.lean#L110-L126

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_68.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdealStatement
import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UpperMatrixUnitKillsUnipotentInvariantOnLeviStatement
import Definitions.hex_53.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetDiagonalBlockActsByInfinitesimalCharacStatement
import Definitions.hex_1e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolicStatement
import Definitions.hex_b5.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieMemCompactFiniteVectorsOfMemStatement
import Definitions.hex_ee.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorFormsStatement
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open GlobalTheory GlobalTheory.SpehInfChar
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SpehInfChar.list_prod_along {ι : Type} {N : ℕ} (ℓ : ι → GA E N) (T : Submodule ℂ (ι → ℂ))
    (l : List (Module.End ℂ (Sm E N) × ℂ))
    (hl : ∀ x ∈ l, ∀ ψ : Sm E N, (fun m => ψ.1 (ℓ m)) ∈ T → ∀ m, (x.1 ψ).1 (ℓ m) = x.2 * ψ.1 (ℓ m)) :
    ∀ ψ : Sm E N, (fun m => ψ.1 (ℓ m)) ∈ T → ∀ m,
      ((l.map Prod.fst).prod ψ).1 (ℓ m) = (l.map Prod.snd).prod * ψ.1 (ℓ m) := by sorry
