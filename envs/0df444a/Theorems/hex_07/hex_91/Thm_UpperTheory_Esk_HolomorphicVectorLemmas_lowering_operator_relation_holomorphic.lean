-- Prove2me | Theorems.hex_07.hex_91.Thm_UpperTheory_Esk_HolomorphicVectorLemmas_lowering_operator_relation_holomorphic
-- name    : UpperTheory.Esk.HolomorphicVectorLemmas.lowering_operator_relation_holomorphic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T18:20:01.222418+00:00
-- url     : https://prove2.me/theorems/07912a32-8b38-55dc-a672-f4bfc20264ae
-- title:
--   Holomorphic Vector Lemmas: lowering operator relation holomorphic
-- statement:
--   The Holomorphic Vector Lemmas construction uses the lowering operator relation holomorphic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L75-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L75-L82

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_bd.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_LoweringOperatorRelationHolomorphic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc Topology
open scoped Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HolomorphicVectorLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.HolomorphicVectorLemmas.lowering_operator_relation_holomorphic {k c} {ω : HChar F} (h : IsOfFinOrder ω) {φ : TR.Sm F 2} (hφ : IsHolV k c ω φ) (v : InfinitePlace F)
    (g : GA F 2) : (TR.Eop v 0 0 φ).1 g = Complex.I * (TR.Eop v 0 1 φ).1 g + (k v : ℂ) / 2 * φ.1 g := by sorry
