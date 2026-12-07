-- Prove2me | Theorems.hex_3f.hex_00.Thm_UpperTheory_GalN_unr_part
-- name    : UpperTheory.GalN.unr_part
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:43.851193+00:00
-- url     : https://prove2.me/theorems/3f00704a-72dc-525e-96d3-69e0665448b3
-- title:
--   Gal N: unr part
-- statement:
--   The Gal N construction uses the unr part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/HeckeCharacterEqualityOfRealisation.lean#L35-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/StringRepresentations/HeckeCharacterEqualityOfRealisation.lean#L35-L46

import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Definitions.hex_8d.hex_b0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_RowRepAtGN
import Definitions.hex_4b.hex_d0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_HeckeCharacterEqualityOfRealisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain

theorem UpperTheory.GalN.unr_part {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N} {w : PlE H} :
    ∀ L : List (Part A.CG), A.unr (isoLoc N A L w) → ∀ p ∈ L, 1 ≤ p.d → A.unr (A.locG p.π w)
  := by sorry
