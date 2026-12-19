-- Prove2me | Theorems.hex_2a.hex_50.Thm_UpperTheory_Esk_HolomorphicVectorLemmas_f_eq
-- name    : UpperTheory.Esk.HolomorphicVectorLemmas.f_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T14:58:30.382134+00:00
-- url     : https://prove2.me/theorems/2a5032ce-98ee-556c-b77c-0041290f34ad
-- title:
--   Holomorphic Vector Lemmas: f eq
-- statement:
--   The Holomorphic Vector Lemmas construction uses the f eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/LoweringOperatorRelationHolomorphic.lean#L125-L133

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_bd.hex_7c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_LoweringOperatorRelationHolomorphic
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_f0.hex_a1.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_f_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_1b.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_GlobTied_f_eq
import Theorems.hex_89.hex_99.Thm_Formalism_L2_SG_Pf_RowDictPf_f_eq
import Theorems.hex_3d.hex_b4.Thm_PI_EntAtD_W_ExponentialCoefficients_f_eq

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

theorem UpperTheory.Esk.HolomorphicVectorLemmas.f_eq {k : InfinitePlace F → ℕ} {f : X (InfinitePlace F) × GF F → ℂ} {φ : GA F 2 → ℂ} (h : Rel k f φ)
    (z : X (InfinitePlace F)) (x : GF F) :
    f (z, x) = φ (TR.infGL F 2 (A z) * finGL F 2 x) * ∏ v, ((|(z v).1.im| ^ (-(k v : ℝ) / 2) : ℝ) : ℂ) := by sorry
