-- Prove2me | Theorems.hex_10.hex_7f.Thm_GlobalTheory_CompanionTheory_HeckeAct_finsum_left
-- name    : GlobalTheory.CompanionTheory.HeckeAct.finsum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:24:06.961282+00:00
-- url     : https://prove2.me/theorems/107f25a1-e9ef-5805-9559-45cd2c7c373e
-- title:
--   Hecke Act: finsum left
-- statement:
--   The Hecke Act construction uses the finsum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexEqCard.lean#L55-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelIndexEqCard.lean#L55-L65

import Mathlib
import Definitions.hex_d3.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviOf
import Definitions.hex_7e.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintEqOfLe
import Definitions.hex_8c.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompactStatement
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_66.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UNInjective
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusHalfLeviAbsDet
import Definitions.hex_e4.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelIndexEqCard
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeAct

theorem GlobalTheory.CompanionTheory.HeckeAct.finsum_left {G : Type} [Group G] (K' : Subgroup G) (φ : G → ℂ) (hφ : ∀ g, ∀ k ∈ K', φ (g * k) = φ g) (x : G) :
    ∑ᶠ q : G ⧸ K', φ (x * q.out) = ∑ᶠ q : G ⧸ K', φ q.out := by sorry
