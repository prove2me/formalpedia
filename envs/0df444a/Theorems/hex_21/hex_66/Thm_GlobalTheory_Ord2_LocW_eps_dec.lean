-- Prove2me | Theorems.hex_21.hex_66.Thm_GlobalTheory_Ord2_LocW_eps_dec
-- name    : GlobalTheory.Ord2.LocW.eps_dec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:29:22.472339+00:00
-- url     : https://prove2.me/theorems/2166e03e-1207-55fa-a60e-0ffb03759ec3
-- title:
--   Loc W: eps dec
-- statement:
--   The Loc W construction uses the eps dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L136-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LocalHeightFrobeniusPlace.lean#L136-L154

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_51.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupProductCoboundaryMod
import Definitions.hex_44.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_KummerTheory_DecGen
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameCochainCocycleExtensionStatement
import Definitions.hex_af.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LocalHeightFrobeniusPlace
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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

theorem GlobalTheory.Ord2.LocW.eps_dec [IsAlgClosure ℚ Ω] {B : ValuationSubring Ω} {w : Pl} {τ : G ℚ Ω} {n : ℕ} (hn : 1 ≤ n)
    (hB : IsPlaceOver B w) (hw : l ^ n ∣ normV w - 1) (hτ : IsFrob B (normV w) τ) :
    ∀ s ∈ Dec (F := ℚ) B, Cg n (eps l s) 1 := by sorry
