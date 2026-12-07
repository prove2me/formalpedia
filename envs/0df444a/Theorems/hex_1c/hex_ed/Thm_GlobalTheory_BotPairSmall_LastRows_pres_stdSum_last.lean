-- Prove2me | Theorems.hex_1c.hex_ed.Thm_GlobalTheory_BotPairSmall_LastRows_pres_stdSum_last
-- name    : GlobalTheory.BotPairSmall.LastRows.pres_stdSum_last
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:14:54.036941+00:00
-- url     : https://prove2.me/theorems/1ced0fd6-b557-5cbe-894d-f68eaca332be
-- title:
--   Last Rows: pres std Sum last
-- statement:
--   The Last Rows construction uses the pres std Sum last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateModulusStandardThetaPresentation.lean#L159-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugateModulusStandardThetaPresentation.lean#L159-L233

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorIntegralPointVacuumRootOfUnitySmul
import Definitions.hex_4b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIntegralPointSkewLatticeUnitVectorSameEigenStatement
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilActionCosetVectorEqTranslateUnitVector
import Definitions.hex_3c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeTranslateUnitVectorVacuumExpansioStatement
import Definitions.hex_e1.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexStandardInfSkewThetaLatticeEqAbsNormPowStatement
import Definitions.hex_86.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewIdealLatticePointRationalNormKillsStatement
import Definitions.hex_8e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAddCharThetaCommutatorPhaseSkewLatticeStatement
import Definitions.hex_d5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerCongruentOfCommutatorPhaseEqStatement
import Definitions.hex_17.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardPrincipalCongruenceTransversalLeAbsNormPowStatement
import Definitions.hex_c3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormSqLeOfRootOfUnityAddCharCombinationStatement
import Definitions.hex_bb.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatIn
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateModulusStandardThetaPresentation
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
open GlobalTheory GlobalTheory.BotPairSmall GlobalTheory.BotPairSmall.LastRows

theorem GlobalTheory.BotPairSmall.LastRows.pres_stdSum_last (D : D7) (δ t0 : ℂ) (hc : Crv D ⊤ δ) {o a d : ℕ} (e0 : VC D a d → ℂ) (hv : oddE0 D ⊤ δ t0 a d e0)
    (ho : o + a = d) (W : WeilO D ⊤ δ a d e0) (𝔪 : Ideal (𝓞 D.host.E)) (h𝔪 : 𝔪 ≠ ⊥) (hco : IsCoprime 𝔪 (D.host.conj • 𝔪))
    (hb : IsCoprime 𝔪 D.host.𝔟) (R : Finset (GA D a)) (hR : ∀ r ∈ R, r ∈ intG D a)
    (huniq : ∀ k ∈ intG D a, ∃! r, r ∈ R ∧ CongOne D 𝔪 (r⁻¹ * k)) :
    Pres D ⊤ δ (Ideal.absNorm 𝔪) e0 (stdSum W 𝔪 o R) := by sorry
