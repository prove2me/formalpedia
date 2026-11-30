-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AffglAssembly.genFin_of_chapters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:29:10.482695+00:00
-- url     : https://prove2.me/submissions/34f35048-06c0-486f-a07a-d42ab4e3863d

import Mathlib
import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_2d.hex_c1.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_ConstantTerm
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Theorems.hex_d2.hex_ca.Thm_GlobalTheory_CompanionTheory_AffglAssembly_genFin_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl Topology Matrix GroundTheory.Automorphic
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AffglAssembly
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.CompanionTheory.AffglAssembly
theorem _root_.solution :
    (∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), CuspFin E a) →
    (∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), (∀ b < a, GenFin E b) →
      ∀ r, 0 < r → r < a → CTFin E a r) →
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), GenFin E a := by
  intro hC hT E _ _ _ a
  induction a using Nat.strong_induction_on with
  | _ a ih => exact genFin_step (hC E a) (hT E a ih)
end GlobalTheory.CompanionTheory.AffglAssembly
