-- Prove2me | Theorems.hex_12.hex_b9.Thm_GlobalTheory_CompanionTheory_ExSubLeaf_exists_central_chain
-- name    : GlobalTheory.CompanionTheory.ExSubLeaf.exists_central_chain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:23:40.353508+00:00
-- url     : https://prove2.me/theorems/12b96731-ce09-592c-a238-dea2ae0b7829
-- title:
--   Ex Sub Leaf: exists central chain
-- statement:
--   The Ex Sub Leaf construction uses the exists central chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean#L139-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceOfSubgroup.lean#L139-L243

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_c4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertiaTypePrimesOfAdmissible
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceOfSubgroup
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.WeilDeligne LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExSubLeaf

theorem GlobalTheory.CompanionTheory.ExSubLeaf.exists_central_chain {Q : Type*} [Group Q] (hQ : Group.IsSolvable Q) (g : Q →* Multiplicative ℤ)
    (hf : Finite g.ker) (φ : Q) (hφ : g φ = Multiplicative.ofAdd 1) (P : Subgroup Q → Prop) (htop : P ⊤)
    (hstep : ∀ U V : Subgroup Q, P V → U ≤ V → ⁅V, V⁆ ≤ U → U.FiniteIndex → P U) :
    ∃ U : Subgroup Q, P U ∧ U.FiniteIndex ∧ ∀ x ∈ U, g x = 1 → x = 1 := by sorry
