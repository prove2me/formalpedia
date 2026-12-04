-- Prove2me | Theorems.hex_35.hex_4b.Thm_UpperTheory_smoothPt_weightedPresentation_of_pointDerivations
-- name    : UpperTheory.smoothPt_weightedPresentation_of_pointDerivations
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T05:42:14.701992+00:00
-- url     : https://prove2.me/theorems/354bd5d4-ee1c-55e8-b337-8df156e50505
-- title:
--   Upper Theory: smooth Pt weighted Presentation of point Derivations
-- statement:
--   The Upper Theory construction uses the smooth Pt weighted Presentation of point Derivations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SmoothPtWeightedPresentationOfPointDerivations.lean#L120-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SymplecticGSp4/SmoothPtWeightedPresentationOfPointDerivations.lean#L120-L131

import Definitions.hex_40.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_ExDefs
import Definitions.hex_58.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_TactVanish
import Definitions.hex_c7.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SmoothPtWeightedPresentationOfPointDerivations
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement

theorem UpperTheory.smoothPt_weightedPresentation_of_pointDerivations :
    ∀ {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l} (D : Raw Ω c), D.Good → ∀ (L : LocBase D) (y : L.B →ₐ[c.O] DualNumber c.O) (j : ℤ × ℤ), (∀ (v : D.T) (g : D.Gp v) (a b : Fin 4), (y ((L.ρ v).hom g a b)).fst = D.r0 g a b ∧ (wt a b ≠ j → (y ((L.ρ v).hom g a b)).snd = 0)) → (∀ x, (y x).fst = L.W.origin L.org x) ∧ ∀ i, i ≠ j → ∀ x ∈ L.W.part i, (y x).snd = 0 := by sorry
