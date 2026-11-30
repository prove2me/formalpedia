-- Prove2me | Theorems.hex_3b.hex_6f.Thm_GlobalTheory_TameTau_ine_fix_root
-- name    : GlobalTheory.TameTau.ine_fix_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:43:38.740002+00:00
-- url     : https://prove2.me/theorems/3b6f2df7-749f-4b89-8d55-38a3290dcf2d
-- title:
--   Tame Tau: ine fix root
-- statement:
--   The Tame Tau construction uses the ine fix root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootEqOfClose.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootEqOfClose.lean#L20-L27

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_bb.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfPowEqOneOfValuationSubLtOne
import Definitions.hex_80.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootEqOfClose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.TameTau

theorem GlobalTheory.TameTau.ine_fix_root {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {A : ValuationSubring Ω}
    {σ : G E Ω} (hσ : σ ∈ Ine (F := E) A) (m : ℕ) (hm : ¬ A.valuation (m : Ω) < 1) {ζ : Ω} (hζ : ζ ^ m = 1) :
    σ ζ = ζ := by sorry
