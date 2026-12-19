-- Prove2me | Theorems.hex_3a.hex_be.Thm_GlobalTheory_Ord2_LocW_eps_ine
-- name    : GlobalTheory.Ord2.LocW.eps_ine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:30:34.564483+00:00
-- url     : https://prove2.me/theorems/3abe1de8-2249-506f-b6e4-d4a71d234567
-- title:
--   Loc W: eps ine
-- statement:
--   The Loc W construction uses the eps ine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L82-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L82-L88

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtensionStatement
import Definitions.hex_af.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlace
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.LocW
open GlobalTheory.Ord2.CupCob
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.LocW.eps_ine [IsAlgClosure ℚ Ω] {B : ValuationSubring Ω} {w : Pl} (hl : ((l : ℕ) : 𝓞 ℚ) ∉ w.asIdeal)
    (hB : IsPlaceOver B w) {a : G ℚ Ω} (ha : a ∈ Ine (F := ℚ) B) : eps l a = 1 := by sorry
