-- Prove2me | Theorems.hex_38.hex_02.Thm_GlobalTheory_MassLinkConj_mulVec_mem_hat
-- name    : GlobalTheory.MassLinkConj.mulVec_mem_hat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T16:36:24.016028+00:00
-- url     : https://prove2.me/theorems/3802d2ba-b9cf-5c46-9fbe-4f79940968d4
-- title:
--   Mass Link Conj: mul Vec mem hat
-- statement:
--   The Mass Link Conj construction uses the mul Vec mem hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryRepresentativesThetaCompatible.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryRepresentativesThetaCompatible.lean#L43-L57

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_19.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryPartIsInvertibleUnitaryAdelic
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_e1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLatticeStatement
import Definitions.hex_93.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalenceStatement
import Definitions.hex_e0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRepresentativesThetaCompatible
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_AdLat_Translate_mulVec_mem_hat
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLinkConj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain
open scoped Matrix

theorem GlobalTheory.MassLinkConj.mulVec_mem_hat (D : D7) {n : ℕ} (β : GL (Fin n) (Formalism.IndefR.Lev.EAf D))
    (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (hβ : Formalism.L2.DIV.IsFrame β Λ)
    (k : GL (Fin n) (Af D.host.F ⊗[D.host.F] D.host.E))
    (hk : Formalism.UG.bc (Formalism.IndefR.Lev.swapAE D) k ∈ Formalism.L2.DIV.St β)
    (x : Fin n → Af D.host.F ⊗[D.host.F] D.host.E) (hx : x ∈ GlobalTheory.AdLat.hat D.host.F (Λ : Set (Fin n → D.host.E))) :
    k.1 *ᵥ x ∈
      GlobalTheory.AdLat.hat D.host.F (Λ : Set (Fin n → D.host.E)) := by sorry
