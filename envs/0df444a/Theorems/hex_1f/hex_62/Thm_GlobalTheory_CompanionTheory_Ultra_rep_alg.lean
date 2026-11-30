-- Prove2me | Theorems.hex_1f.hex_62.Thm_GlobalTheory_CompanionTheory_Ultra_rep_alg
-- name    : GlobalTheory.CompanionTheory.Ultra.rep_alg
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:21:32.824941+00:00
-- url     : https://prove2.me/theorems/1f624045-9881-455f-b12f-7ac25dd760ed
-- title:
--   Ultra: rep alg
-- statement:
--   The Ultra construction uses the rep alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsProperSpreadsOut.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsProperSpreadsOut.lean#L109-L115

import Mathlib
import Definitions.hex_86.hex_12.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_SchemeModels
import Definitions.hex_6a.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteAffineCover
import Definitions.hex_ba.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsProperSpreadsOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ultra
variable {R₀ R : Type} [CommRing R₀] [CommRing R] {X Y : Scheme.{0}}
  (f₀ : X ⟶ Spec (CommRingCat.of R₀))
variable {f₀}
variable (f₀)
variable {ι : Type} (U : Ultrafilter ι) {T V K : ι → Type} [∀ i, CommRing (T i)]
  [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, ValuationRing (V i)] [∀ i, Field (K i)]
  [∀ i, Algebra (V i) (K i)] [∀ i, IsFractionRing (V i) (K i)]
  (ψ : ∀ i, R₀ →+* T i)
  (a : ∀ i, Spec (CommRingCat.of (K i)) ⟶ pullback f₀ (Spec.map (CommRingCat.ofHom (ψ i))))
  (β : ∀ i, T i →+* V i)
omit [∀ i, ValuationRing (V i)] [∀ i, IsFractionRing (V i) (K i)]

theorem GlobalTheory.CompanionTheory.Ultra.rep_alg {B : Type} [CommRing B] {h : ∀ i, B → V i} {g : B →+* Ult U V} (r : Rep U h g) :
    Rep U (fun i b => algebraMap (V i) (K i) (h i b))
      ((algebraMap (Ult U V) (Ult U K)).comp g) := by sorry
