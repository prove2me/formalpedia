-- Prove2me | Theorems.hex_11.hex_d3.Thm_GlobalTheory_GluedExp_datum_expand
-- name    : GlobalTheory.GluedExp.datum_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:08:31.577319+00:00
-- url     : https://prove2.me/theorems/11d39817-efd1-5fe2-bba3-912a98b9c411
-- title:
--   Glued Exp: datum expand
-- statement:
--   The Glued Exp construction uses the datum expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeFiniteExpansionsLocalField.lean#L92-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/GluedLatticeFiniteExpansionsLocalField.lean#L92-L119

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactQLat
import Definitions.hex_93.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalField
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_db.hex_94.Thm_GlobalTheory_LastSteps_cosetInd_eq
import Theorems.hex_9c.hex_92.Thm_GlobalTheory_LastSteps_datum_eq
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_LastSteps_dual_ext
import Theorems.hex_cc.hex_39.Thm_GlobalTheory_LastSteps_exists_dual
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_LastSteps_exists_lifts
import Theorems.hex_c0.hex_ae.Thm_GlobalTheory_LastSteps_finsum_ofDual
import Theorems.hex_56.hex_a1.Thm_GlobalTheory_LastSteps_finsum_split
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_LastSteps_inDual_of_lifts
import Theorems.hex_5b.hex_d7.Thm_GlobalTheory_LastSteps_lastPair_hasVal
import Theorems.hex_ce.hex_0c.Thm_GlobalTheory_LastSteps_lifts_unique
import Theorems.hex_f8.hex_84.Thm_GlobalTheory_LastSteps_term_ne_zero
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_LastSteps_term_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData ValuativeRel IsLocalRing Matrix
open GlobalTheory.LastSteps (exists_dual dual_ext finsum_split finsum_ofDual exists_lifts lifts_unique cosetInd_eq
  inDual_of_lifts term_ne_zero term_zero datum_eq lastPair_hasVal)
noncomputable section
open GlobalTheory GlobalTheory.GluedExp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n n' : Type}
  [Fintype n] [Fintype n']
open Classical

theorem GlobalTheory.GluedExp.datum_expand (q : Unif k) (χ : AddChar 𝓀[k] ℂ) (hχ : χ ≠ 1) (L : Submodule 𝒪[k] (n → k)) [L.IsLattice k]
    (P : Pair k n') (x₀ : Matrix n n' k) (y : n → k) :
    datum q P L x₀ y = ((resCard k : ℂ) ^ Fintype.card n)⁻¹ *
      ∑ᶠ f : Module.Dual 𝓀[k] (Red L), term q χ 1 P L f x₀ *
        (if h : y ∈ L then χ (-f (Red.mk L ⟨y, h⟩)) else 0) := by sorry
