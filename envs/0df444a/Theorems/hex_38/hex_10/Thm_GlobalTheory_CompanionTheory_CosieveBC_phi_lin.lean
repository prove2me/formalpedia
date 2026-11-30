-- Prove2me | Theorems.hex_38.hex_10.Thm_GlobalTheory_CompanionTheory_CosieveBC_phi_lin
-- name    : GlobalTheory.CompanionTheory.CosieveBC.phi_lin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:50.50993+00:00
-- url     : https://prove2.me/theorems/3810e4b5-64dc-5b16-b518-079e4e326649
-- title:
--   Cosieve BC: phi lin
-- statement:
--   The Cosieve BC construction uses the phi lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MvFGExact.lean#L116-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MvFGExact.lean#L116-L119

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
import Definitions.hex_14.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubsingletonTensor
import Definitions.hex_92.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MvFGExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
open GlobalTheory.CompanionTheory.CosieveMV
universe w' v' u'
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C]
  {C' : Type u'} [Category.{v'} C'] (G : C' ⥤ C) {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (N i)] (F : ι → (C ⥤ ModuleCat.{w} R)) (F' : C' ⥤ ModuleCat.{w'} R')
  (τ : ∀ i, N i → ∀ T : C', (F i).obj (G.obj T) →ₛₗ[σ] F'.obj T)
  (hτ : ∀ i n {T T' : C'} (φ : T ⟶ T') x, τ i n T' (((F i).map (G.map φ)).hom x) = (F'.map φ).hom (τ i n T x))
variable {G F F' τ hτ}

theorem GlobalTheory.CompanionTheory.CosieveBC.phi_lin (hadd : ∀ i n n' T x, τ i (n + n') T x = τ i n T x + τ i n' T x)
    (hsm : ∀ i (r : R) n T x, τ i (r • n) T x = σ r • τ i n T x) {W : ObjectProperty C} {W' : ObjectProperty C'}
    (h : ∀ T, W' T → W (G.obj T)) : Lin (Phi G F F' τ hτ h) := by sorry
