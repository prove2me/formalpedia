-- Prove2me | Theorems.hex_29.hex_28.Thm_GlobalTheory_SelOrder_order_formula
-- name    : GlobalTheory.SelOrder.order_formula
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:49:53.559263+00:00
-- url     : https://prove2.me/theorems/29284bf9-ec70-5fa6-952b-99d2cb56157e
-- title:
--   Sel Order: order formula
-- statement:
--   The Sel Order construction uses the order formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerOrderFormulaDualSelmer.lean#L51-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerOrderFormulaDualSelmer.lean#L51-L146

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_25.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionOrderAboveLFiniteModulesStatement
import Definitions.hex_97.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GreenbergWilesPairStatement
import Definitions.hex_ca.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalDualityPerfectPairFiniteModulesStatement
import Definitions.hex_92.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PairingEquivariantStatement
import Definitions.hex_d4.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousAlgebraMapPadicInt
import Definitions.hex_ac.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountOfSetup
import Definitions.hex_9e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoGaloisInvariantsTorsionCoeffOfSelmerSetup
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalConditionAboveLSaturatedOfSelmerSetup
import Definitions.hex_79.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerObstructionLeResidualSelmerSimpleExtension
import Definitions.hex_d0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerOrderFormulaDualSelmer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
open GlobalTheory GlobalTheory.SelOrder
open Formalism.GaloisCohomology
variable {F Ω : Type} [Field F] [NumberField F] [IsTotallyComplex F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  (l : ℕ) [Fact l.Prime] (n : ℕ) {Λ W W' : Type} [CommRing Λ]
  [AddCommGroup W] [Module Λ W] [TopologicalSpace W] [DiscreteTopology W] [Finite W]
  [AddCommGroup W'] [Module Λ W'] [TopologicalSpace W'] [DiscreteTopology W'] [Finite W']

theorem GlobalTheory.SelOrder.order_formula (hPT : PoitouTateTotallyComplex) (hLF : LocalFiniteness) (hLD : LocalTateDuality)
    (hLE : LocalEulerChar) (hGF : GlobalFiniteness) (hGE : GlobalEulerChar)
    (ρ : Representation Λ (G F Ω) W) (ρ' : Representation Λ (G F Ω) W') (P : W →+ W' →+ ZMod (l ^ n)) (hn : 0 < n)
    (hc : ContAction ρ) (hc' : ContAction ρ') (hl : ∀ x, (∀ y, P x y = 0) → x = 0) (hr : ∀ y, (∀ x, P x y = 0) → y = 0)
    (hP : ∀ g x y, P (ρ g x) (ρ' g y) = ((cycMod F Ω l n g : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) * P x y)
    (A : Places F Ω) (T : Set (HeightOneSpectrum (𝓞 F))) (hT : T.Finite) (Q : Finset (HeightOneSpectrum (𝓞 F)))
    (hTl : ∀ v ∈ T, v ∉ placesOver F l) (hQl : ∀ v ∈ Q, v ∉ placesOver F l)
    (hur : ∀ v, v ∉ placesOver F l → v ∉ T → v ∉ Q → ∀ B : ValuationSubring Ω, IsPlaceOver B v →
      ∀ τ ∈ Ine (F := F) B, ρ τ = 1 ∧ ρ' τ = 1)
    (L : ∀ v, Submodule Λ (H1 (ρ.comp (Dec (F := F) (A.1 v)).subtype))) (C : Set (H1 ρ'))
    (hC : ∀ c, c ∈ C ↔ ∃ y : Z1 ρ',
      ((∀ v, v ∉ placesOver F l → v ∉ T → v ∉ Q → ∀ τ ∈ Ine (F := F) (A.1 v), y.1 τ = 0) ∧
        (∀ v, v ∈ T ∨ v ∈ Q → ∃ m, ∀ g ∈ Dec (F := F) (A.1 v), y.1 g = ρ' g m - m) ∧
        ∀ v ∈ placesOver F l, ∀ x : Z1 (ρ.comp (Dec (F := F) (A.1 v)).subtype), Submodule.Quotient.mk x ∈ L v →
          CupB (fun g : Dec (F := F) (A.1 v) => ((cycMod F Ω l n g.1 : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)))
            (fun g m => ρ' g.1 m) P x.1 (fun g => y.1 g.1)) ∧ c = Submodule.Quotient.mk y)
    (h0 : H0 ρ = ⊥) (h0' : H0 ρ' = ⊥) (hT0 : ∀ v ∈ T, H0 (ρ'.comp (Dec (F := F) (A.1 v)).subtype) = ⊥)
    (hcount : ∏ᶠ v ∈ placesOver F l, Nat.card (L v) =
      (∏ᶠ v ∈ placesOver F l, Nat.card (H0 (ρ.comp (Dec (F := F) (A.1 v)).subtype))) *
        Nat.card W ^ InfinitePlace.nrComplexPlaces F) :
    Finite C ∧ Nat.card (SelAll ρ A (bkCond ρ A l (T ∪ ↑Q) L)) =
      Nat.card C * ∏ v ∈ Q, Nat.card (H0 (ρ'.comp (Dec (F := F) (A.1 v)).subtype)) := by sorry
