-- Prove2me | Theorems.hex_1b.hex_3a.Thm_GlobalTheory_TameTau_root_eq_of_close
-- name    : GlobalTheory.TameTau.root_eq_of_close
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:57:12.736484+00:00
-- url     : https://prove2.me/theorems/1b3ac7a4-50e8-440a-aa4e-b5a691baeddd
-- title:
--   Tame Tau: root eq of close
-- statement:
--   The Tame Tau construction uses the root eq of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootEqOfClose.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RootEqOfClose.lean#L9-L18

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

theorem GlobalTheory.TameTau.root_eq_of_close {Ω : Type*} [Field Ω] (A : ValuationSubring Ω) (m : ℕ) {ζ ζ' : Ω}
    (h : ζ ^ m = 1) (h' : ζ' ^ m = 1) (hm : ¬ A.valuation (m : Ω) < 1)
    (hc : A.valuation (ζ - ζ') < 1) : ζ = ζ' := by sorry
