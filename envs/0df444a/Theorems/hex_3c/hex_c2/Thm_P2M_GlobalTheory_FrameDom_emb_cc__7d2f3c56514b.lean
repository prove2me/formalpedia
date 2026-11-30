-- Prove2me | Theorems.hex_3c.hex_c2.Thm_P2M_GlobalTheory_FrameDom_emb_cc__7d2f3c56514b
-- name    : P2M_GlobalTheory_FrameDom_emb_cc__7d2f3c56514b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:19.4045+00:00
-- url     : https://prove2.me/theorems/3cc20e56-abc9-4adc-9f67-34c4b16b2cdd
-- title:
--   P2 M Global Theory Frame Dom emb cc  7d2f3c56514b: P2 M Global Theory Frame Dom emb cc  7d2f3c56514b
-- statement:
--   The P2 M Global Theory Frame Dom emb cc  7d2f3c56514b construction uses the P2 M Global Theory Frame Dom emb cc  7d2f3c56514b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalIsometryMapsFlagDomainFrames.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RationalIsometryMapsFlagDomainFrames.lean#L15-L17

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_b3.hex_50.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalIsometryMapsFlagDomainFrames
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_c6.Thm_P2M_Formalism_L2_Pj_FJ_emb_cc__a0a14d96c40b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.FrameDom
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_GlobalTheory_FrameDom_emb_cc__7d2f3c56514b (τ : E →+* ℂ) (x : E) : τ (cc x) = conj (τ x) := by sorry

alias «GlobalTheory».«FrameDom».«emb_cc'» := P2M_GlobalTheory_FrameDom_emb_cc__7d2f3c56514b
