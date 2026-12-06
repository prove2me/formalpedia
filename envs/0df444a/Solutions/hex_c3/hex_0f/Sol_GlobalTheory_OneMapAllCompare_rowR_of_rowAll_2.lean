-- Prove2me | solution 2 for GlobalTheory.OneMapAllCompare.rowR_of_rowAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:25:21.891732+00:00
-- url     : https://prove2.me/submissions/8660e821-afb3-4e8c-852c-78e676969453

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
import Theorems.hex_5f.hex_58.Thm_GlobalTheory_OneMapAllCompare_second_level_eq_one
import Theorems.hex_ec.hex_57.Thm_GlobalTheory_OneMapAllCompare_phRat_iff
import Theorems.hex_08.hex_dd.Thm_GlobalTheory_OneMapAllCompare_equivAt_congr
import Theorems.hex_37.hex_d7.Thm_GlobalTheory_OneMapAllCompare_rowR_iff
import Theorems.hex_3b.hex_8d.Thm_GlobalTheory_OneMapAllCompare_rowAll_iff
import Theorems.hex_ac.hex_13.Thm_GlobalTheory_OneMapAllCompare_guards_iff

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
variable (O : ∀ i, OMDat T.toCore R i Unit (fun _ => A.μ0)) (ph : Fin D.R.m → ℂ)
variable {T R κ v₀ O ph}
namespace GlobalTheory.OneMapAllCompare
theorem _root_.solution {i : Fin D.R.m} (hV : T.V ((i : ℕ) + 1) T.toCore.σ₀ = Wc D i) (hp : OMPins T R κ v₀ O i)
    (ht : PhaseTie T R κ v₀ O ph i) (hL : LevUnique T R i) (h0 : OneMapRow0 T R κ v₀ O i)
    (h : IotaEmbeddingColumns.PlaceGuard T R → IotaEmbeddingColumns.RowAll T R κ v₀ i hV (T.cE ((i : ℕ) + 1) T.toCore.σ₀) (ph i)) :
    OneMapRowR T R κ v₀ O ph i := by
  refine (rowR_iff T R κ v₀ O ph i hV).2 ⟨h0, fun hg => ?_⟩
  obtain ⟨O', h', -⟩ := (rowAll_iff T R κ v₀ i hV _ _).1 (h ((guards_iff hp).2 hg))
  exact ⟨O', h', (equivAt_congr κ (O i) O' (second_level_eq_one hp.2.cov ()) (hL _ _ hp.2.lift.lev h'.1.lift.lev) _).1 (ht h0).1,
    (phRat_iff κ v₀ (O i) hV _ _).1 (ht h0).2.2⟩
end GlobalTheory.OneMapAllCompare
