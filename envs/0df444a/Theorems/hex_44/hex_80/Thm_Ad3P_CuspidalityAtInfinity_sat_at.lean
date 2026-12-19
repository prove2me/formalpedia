-- Prove2me | Theorems.hex_44.hex_80.Thm_Ad3P_CuspidalityAtInfinity_sat_at
-- name    : Ad3P.CuspidalityAtInfinity.sat_at
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:23:20.50149+00:00
-- url     : https://prove2.me/theorems/44802512-730a-5254-a6ba-71a68ea89721
-- title:
--   Cuspidality At Infinity: sat at
-- statement:
--   The Cuspidality At Infinity construction uses the sat at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L555-L603
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/CyclicCharacterEigen/FinsumOfIntegral.lean#L555-L603

import Definitions.hex_67.hex_96.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_PropEG
import Definitions.hex_01.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_PCuspSSDB
import Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
import Definitions.hex_8d.hex_b8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphZero
import Definitions.hex_9e.hex_1b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_SphDict
import Definitions.hex_b6.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_MemIffLocal
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_PsiLoc
import Definitions.hex_04.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_HolRep
import Definitions.hex_98.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CentralCharacters_QdetMemAdjSub
import Definitions.hex_03.hex_4f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_CyclicCharacterEigen_FinsumOfIntegral
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_4e.hex_d8.Thm_KStar_Ram_HostDataOf_card
import Theorems.hex_72.hex_a6.Thm_KStar_Ram_HostData_card
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial UpperTheory.V UpperTheory.V.Af Matrix
open Ad3P Ad3P.CuspidalityAtInfinity
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GlobalTheory.CuspRep (locGL finGL)

theorem Ad3P.CuspidalityAtInfinity.sat_at (PH : UpperTheory.V.Af.HypothesesH) (π₀ : TR.CuspSub ℚ 3) {φ ψ : TR.Sm ℚ 3} (hψ : ψ ∈ π₀.V) (h0 : ψ ≠ 0)
    (hz : ∀ z : Module.End ℂ (TR.Sm ℚ 3), (∀ V, TR.IsStable V → ∀ x ∈ V, z x ∈ V) → ∀ c : ℂ, z φ = c • φ → z ψ = c • ψ)
    (w : Ad3.Pl) (B : Multiset ℂˣ) (hB : B.card = 3)
    (hinv : ∀ k ∈ GlobalTheory.LFun.KGL w 3, ∀ g, φ.1 (g * finGL ℚ 3 (locGL ℚ 3 w k)) = φ.1 g)
    (heig : ∀ j ≤ 3, ∀ g, ∑ᶠ c : GL (Fin 3) (Ad3.Qv w) ⧸ GlobalTheory.LFun.KGL w 3,
      Formalism.UG.Tj ℂ 3 (Formalism.UG.Ov ℚ w) (uz w) j c.out * φ.1 (g * finGL ℚ 3 (locGL ℚ 3 w c.out)) =
        GlobalTheory.LFun.satEig (Formalism.UG.qV ℚ w) 3 B j * φ.1 g) :
    π₀.HasSat w B := by sorry
