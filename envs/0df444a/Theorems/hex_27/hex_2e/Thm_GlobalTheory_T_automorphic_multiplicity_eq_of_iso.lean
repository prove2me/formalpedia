-- Prove2me | Theorems.hex_27.hex_2e.Thm_GlobalTheory_T_automorphic_multiplicity_eq_of_iso
-- name    : GlobalTheory.T.automorphic_multiplicity_eq_of_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:24:39.934343+00:00
-- url     : https://prove2.me/theorems/272e8a8f-73f0-56e6-a9bd-21b1b7054c51
-- title:
--   T: automorphic multiplicity eq of iso
-- statement:
--   The T construction uses the automorphic multiplicity eq of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutomorphicMultiplicityEqOfIsoStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AutomorphicMultiplicityEqOfIsoStatement.lean#L7-L9

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicMultiplicityEqOfIso
import Mathlib
import Definitions.hex_da.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InfOfNodupAlg
import Definitions.hex_8b.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicMultiplicityEqOfIsoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.automorphic_multiplicity_eq_of_iso : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (π π' : NG.AutRep L n),
    π.Iso π' → π.mult = π'.mult := by sorry
