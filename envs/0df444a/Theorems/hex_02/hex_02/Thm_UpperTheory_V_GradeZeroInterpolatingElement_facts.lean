-- Prove2me | Theorems.hex_02.hex_02.Thm_UpperTheory_V_GradeZeroInterpolatingElement_facts
-- name    : UpperTheory.V.GradeZeroInterpolatingElement.facts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:40.661231+00:00
-- url     : https://prove2.me/theorems/02029001-c55c-53a5-9d65-87f130c5bb41
-- title:
--   Grade Zero Interpolating Element: facts
-- statement:
--   The Grade Zero Interpolating Element construction uses the facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/LMemMax.lean#L280-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/LMemMax.lean#L280-L341

import Definitions.hex_6e.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LocDefs
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_37.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_DecCyc
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_cb.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_ClassFieldRamification_KwAbs
import Definitions.hex_f8.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_LMemMax
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.V.GradeZeroInterpolatingElement.facts :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → (∀ p ∈ D.Sb, p.Prime ∧ p ≠ l ∧ l ∣ p - 1 ∧ ∀ g ∈ D.Gp p, Raw.bar D.om g = 1) ∧ (∀ v ∈ D.T, D.sg v ∈ D.Gp v ∧ Raw.bar D.om (D.sg v) = 1 ∧ ∀ i j, lamW i ≠ lamW j → Raw.bar (D.ps i) (D.sg v) ≠ Raw.bar (D.ps j) (D.sg v)) ∧ (∀ i, D.UnrT (D.ps i) 1) ∧ (∀ i, ∀ s ∈ D.Ip l ⊓ D.ψ.ker ⊓ D.om.ker, D.ps i s = chiO ℚ Ω l c.O s ^ D.wts4 i) ∧ (∀ p ∈ D.Sb, ∀ s ∈ D.Ip p, D.al s = 1 ∧ D.Psi s = D.ψ s ∧ D.th s = D.ψ s) ∧ (∀ i, D.ps i * D.ps i.rev = D.th) ∧ Function.Injective (fun i => (D.ps i D.s0 : c.O)) ∧ (D.al D.cc = -1 ∧ D.be D.cc = -1 ∧ D.th D.cc = -1) ∧ D.ph ∈ D.Gp l ∧ D.rbar D.ph = D.rbar (D.sg l) ∧ (∀ i, AdicCont (maximalIdeal c.O) fun g => (D.ps i g : c.O)) ∧ IsOpen (D.rbar.ker : Set (G ℚ Ω)) ∧ IsOpen (D.om.ker : Set (G ℚ Ω)) ∧ (∀ i A, Raw.Away D.S A → Ine (F := ℚ) A ≤ (D.ps i).ker) := by sorry
