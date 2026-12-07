-- Prove2me | Theorems.hex_21.hex_3b.Thm_P2M_PositivityTheory_ThKW_AutEtaA_exists_half_abstract__9835fd366c4e
-- name    : P2M_PositivityTheory_ThKW_AutEtaA_exists_half_abstract__9835fd366c4e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:30:17.436477+00:00
-- url     : https://prove2.me/theorems/213b27f2-511a-5a0e-95ac-4192d6824496
-- title:
--   P2 M Positivity Theory Th KW Aut Eta A exists half abstract  9835fd366c4e: P2 M Positivity Theory Th KW Aut Eta A exists half abstract  9835fd366c4e
-- statement:
--   The P2 M Positivity Theory Th KW Aut Eta A exists half abstract  9835fd366c4e construction uses the P2 M Positivity Theory Th KW Aut Eta A exists half abstract  9835fd366c4e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaA.lean#L111-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutEtaA.lean#L111-L219

import Definitions.hex_bc.hex_88.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutDef
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_64.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmQuadraticCharacterEqProdRealSigns
import Definitions.hex_b0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRealSpanEqConjFixedPrimeMulRelNorm
import Definitions.hex_61.hex_39.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutEtaA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.AutEtaA
open GlobalTheory.SplitDetCharF

theorem P2M_PositivityTheory_ThKW_AutEtaA_exists_half_abstract__9835fd366c4e {F T T' : Type} [Field F] [NumberField F] [CommRing T] [CommRing T']
    (j : AF F →+* T) (c : T →+* T) (p : T →+* T') (δ : T) (d : 𝓞 F) (hd0 : (d : F) ≠ 0) (hinj : Function.Injective j)
    (hcj : ∀ a, c (j a) = j a) (hcδ : c δ = -δ) (hδ2 : δ * δ = j (algebraMap F (AF F) (d : F)))
    (hdec : ∀ z, ∃ a b, z = j a + j b * δ) (hinf : ∀ α, p (j (pairA F 0 α)) = 0) :
    ∃ (ε : T) (ι : Af F), ε * ε = ε ∧ ε * c ε = 0 ∧ p ε = 0 ∧ ε + c ε = j (pairA F 0 ι) ∧
      (∀ v, (evalV F v ι = 1 ∧ IsSquare (algebraMap F (Fv F v) (d : F))) ∨
        (evalV F v ι = 0 ∧ ¬ IsSquare (algebraMap F (Fv F v) (d : F)))) ∧
      ∀ e, (e * e = e ∧ e * c e = 0 ∧ ∃ v η, IsPlaceIdemF F v η ∧ e + c e = j η) →
        (ε * e = e ∧ ε * c e = 0) ∨ (ε * e = 0 ∧ ε * c e = c e) := by sorry

alias «PositivityTheory».«ThKW».«AutEtaA».«exists_half_abstract'» := P2M_PositivityTheory_ThKW_AutEtaA_exists_half_abstract__9835fd366c4e
