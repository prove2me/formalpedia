-- Prove2me | Theorems.hex_42.hex_c5.Thm_GlobalTheory_CompanionTheory_CtMulSplit_twist_mul
-- name    : GlobalTheory.CompanionTheory.CtMulSplit.twist_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:55:28.679357+00:00
-- url     : https://prove2.me/theorems/42c595a0-b2fd-55c1-9488-e1425f9b2c34
-- title:
--   Ct Mul Split: twist mul
-- statement:
--   The Ct Mul Split construction uses the twist mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermMultiplicative.lean#L91-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermMultiplicative.lean#L91-L98

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_2a.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHeckeStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_4d.Thm_Formalism_MainNotions_BridgeLemma_twist_mul
import Theorems.hex_c1.hex_66.Thm_GlobalTheory_CuspRep_CG_twist_mul
import Theorems.hex_51.hex_a4.Thm_GlobalTheory_CuspRep_CuspSub_twist_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_c6.hex_50.Thm_GlobalTheory_UnitLemma_Desc_twist_mul
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtMulSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.CtMulSplit.twist_mul (a b : ℕ) (w : Pl E) (μ : (w.adicCompletion E)ˣ →* ℂˣ)
    (hμ : ∀ u : (w.adicCompletion E)ˣ, ordL (u : w.adicCompletion E) = 0 → μ u = 1) (x y : GLw a w × GLw b w) :
    μ ((-1) ^ (a * b) * GeneralLinearGroup.det (x * y).1 ^ b * GeneralLinearGroup.det (x * y).2 ^ a) =
      μ ((-1) ^ (a * b) * GeneralLinearGroup.det x.1 ^ b * GeneralLinearGroup.det x.2 ^ a) *
        μ ((-1) ^ (a * b) * GeneralLinearGroup.det y.1 ^ b * GeneralLinearGroup.det y.2 ^ a) := by sorry
