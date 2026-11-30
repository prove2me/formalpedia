-- Prove2me | Theorems.hex_21.hex_23.Thm_GlobalTheory_ZM_FormsFamily_map_cmp_formsIn
-- name    : GlobalTheory.ZM.FormsFamily.map_cmp_formsIn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:09:56.159832+00:00
-- url     : https://prove2.me/theorems/21237c90-cad3-55ae-a114-a3d21a796af6
-- title:
--   Forms Family: map cmp forms In
-- statement:
--   The Forms Family construction uses the map cmp forms In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L65-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/EvalEqZeroOfMemVanIdeal.lean#L65-L86

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]

theorem GlobalTheory.ZM.FormsFamily.map_cmp_formsIn (B : Type) [CommRing B] [Algebra R B] (I : Ideal (MvPolynomial σ R))
    (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I) (e : ℕ) :
    ((formsIn I e).baseChange B).map (cmp B e) =
      homogeneousSubmodule σ B e ⊓ (I.map (map (algebraMap R B))).restrictScalars B := by sorry
