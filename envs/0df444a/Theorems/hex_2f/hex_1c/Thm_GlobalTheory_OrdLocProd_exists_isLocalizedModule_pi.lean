-- Prove2me | Theorems.hex_2f.hex_1c.Thm_GlobalTheory_OrdLocProd_exists_isLocalizedModule_pi
-- name    : GlobalTheory.OrdLocProd.exists_isLocalizedModule_pi
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:29:55.817037+00:00
-- url     : https://prove2.me/theorems/2f1c2e93-b988-52be-bd1a-8644e447a7ae
-- title:
--   Ord Loc Prod: exists is Localized Module pi
-- statement:
--   The Ord Loc Prod construction uses the exists is Localized Module pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionChartSpreadsToFiniteFree.lean#L18-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionChartSpreadsToFiniteFree.lean#L18-L86

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_d7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechartTranslateOrderStatement
import Definitions.hex_2f.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFiniteSemiabelianOverAlgClosedStatement
import Definitions.hex_f6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionChartSpreadsToFiniteFree
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.OrdLocProd

theorem GlobalTheory.OrdLocProd.exists_isLocalizedModule_pi {R K C T : Type} [CommRing R] [CommRing K] [Algebra R K] [CommRing C] [Algebra R C]
    [CommGroup T] [Finite T] (r : R) (hr : IsUnit (algebraMap R C r)) (t : (C →ₐ[R] K) → T) (H : Subgroup T)
    (hH : ∀ x, x ∈ H ↔ ∃ ψ, t ψ = x) (O : Subalgebra R (T → K))
    (hsep : ∀ a : C, (∀ ψ : C →ₐ[R] K, ψ a = 0) → a = 0)
    (hres : ∀ f ∈ O, ∀ s : T, ∃ a : C, ∀ ψ : C →ₐ[R] K, ψ a = f (s * t ψ))
    (hext : ∀ (s : T) (u : C), ∃ (k : ℕ) (g : T → K), g ∈ O ∧ (∀ ψ : C →ₐ[R] K, g (s * t ψ) = algebraMap R K r ^ k * ψ u) ∧
      ∀ x, (∀ ψ : C →ₐ[R] K, x ≠ s * t ψ) → g x = 0) :
    ∃ ϕ : O →ₗ[R] (T ⧸ H → C), IsLocalizedModule (Submonoid.powers r) ϕ := by sorry
