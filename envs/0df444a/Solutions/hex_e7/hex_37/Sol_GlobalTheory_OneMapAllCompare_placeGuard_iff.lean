-- Prove2me | solution 1 for GlobalTheory.OneMapAllCompare.placeGuard_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:59.508581+00:00
-- url     : https://prove2.me/submissions/e788981c-97d2-4483-9faf-90e3a967a59f

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_56.hex_60.Thm_GlobalTheory_OneMapAllCompare_under_eq_iff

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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapAllCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution : IotaEmbeddingColumns.PlaceGuard T R ↔ QGuard R ∧ TypeCoprime T R := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun t P hP P' hP' h => h1 t P hP P' hP' ((under_eq_iff P P').2 h), fun t P hP => h2 t P (Or.inr hP)⟩,
      fun P hP => h2 A.μ0 P (Or.inl hP)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun t P hP P' hP' h => h1 t P hP P' hP' ((under_eq_iff P P').1 h), fun t P hP => hP.elim (h3 P) (h2 t P)⟩
end GlobalTheory.OneMapAllCompare
