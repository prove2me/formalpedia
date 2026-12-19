-- Prove2me | Theorems.hex_48.hex_9b.Thm_UpperTheory_Esk_HolomorphicVectorLemmas_fin_expU
-- name    : UpperTheory.Esk.HolomorphicVectorLemmas.fin_expU
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T15:00:40.981467+00:00
-- url     : https://prove2.me/theorems/489b4664-3f50-5806-8889-b6c70ef87aef
-- title:
--   Holomorphic Vector Lemmas: fin exp U
-- statement:
--   The Holomorphic Vector Lemmas construction uses the fin exp U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L33-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L33-L43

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
open UpperTheory.V.TR
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem UpperTheory.Esk.HolomorphicVectorLemmas.fin_expU {ω : HChar F} (h : IsOfFinOrder ω) (z : Rinf F) : ω.1 (infId F (expU z)) = 1 := by sorry
