-- Prove2me | Theorems.hex_33.hex_f6.Thm_P2M_GlobalTheory_SplitFlag_splitVec_sub__b14c8cd72ffc
-- name    : P2M_GlobalTheory_SplitFlag_splitVec_sub__b14c8cd72ffc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:28:03.658022+00:00
-- url     : https://prove2.me/theorems/33f6ba86-785c-574f-8013-580b6ec37813
-- title:
--   P2 M Global Theory Split Flag split Vec sub  b14c8cd72ffc: P2 M Global Theory Split Flag split Vec sub  b14c8cd72ffc
-- statement:
--   The P2 M Global Theory Split Flag split Vec sub  b14c8cd72ffc construction uses the P2 M Global Theory Split Flag split Vec sub  b14c8cd72ffc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIsotropicFlagUnipotentIffSplitChainTrivial.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemIsotropicFlagUnipotentIffSplitChainTrivial.lean#L17-L18

import Mathlib
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_5c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagParabolicIffSplitPlaceChain
import Definitions.hex_8b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIsotropicFlagUnipotentIffSplitChainTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SplitFlag
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp extSub coordR act)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {V : Formalism.BasicNotions.HSpace E} {v : HeightOneSpectrum (𝓞 F)}

theorem P2M_GlobalTheory_SplitFlag_splitVec_sub__b14c8cd72ffc (τ : E →ₐ[F] Fv F v) (y z : Fin V.rank → Fv F v ⊗[F] E) :
    splitVec τ (y - z) = splitVec τ y - splitVec τ z := by sorry

alias «GlobalTheory».«SplitFlag».«splitVec_sub'» := P2M_GlobalTheory_SplitFlag_splitVec_sub__b14c8cd72ffc
