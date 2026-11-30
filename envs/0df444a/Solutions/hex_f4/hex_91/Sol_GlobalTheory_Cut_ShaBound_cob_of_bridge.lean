-- Prove2me | solution 1 for GlobalTheory.Cut.ShaBound.cob_of_bridge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:30:50.895951+00:00
-- url     : https://prove2.me/submissions/6eb32cf2-a5c0-4a1b-b416-e333dc67b5a0

import Mathlib
import Definitions.hex_17.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LenCob
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActDEqOfEqOne
import Definitions.hex_12.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthCyclotomicBlockCocyclesLeSha
import Theorems.hex_72.hex_b8.Thm_GlobalTheory_Cut_ShaBound_toLLK_surj
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_Cut_ShaBound_vecS_mulVec
import Theorems.hex_6e.hex_f3.Thm_GlobalTheory_CutTrivIne_eq_zero_of_phi
import Theorems.hex_55.hex_19.Thm_P2M_Formalism_MainNotions_N_Br___bijective_afb8fdf27d2e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Cut
open Formalism.GaloisCohomology Pointwise
open GlobalTheory GlobalTheory.Cut GlobalTheory.Cut.ShaBound
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {Gw : Subgroup (Ω ≃ₐ[E] Ω)}
  {O : Type} [CommRing O] [IsDomain O] [Algebra ℤ_[l] O] [TopologicalSpace O]
set_option synthInstance.maxHeartbeats 400000
namespace GlobalTheory.Cut.ShaBound
theorem _root_.solution (B : LocBridge l E Ω Gw O) {k : ℕ} (M : ↥Gw →* Matrix (Fin k) (Fin k) O)
    (c : ↥Gw → KOG O k) (hc : (fun g => Br.phi B k (c (Br.ι B g))) ∈ BD (Br.lat B M)) :
    ∃ m, ∀ g, c g = WKG M g m - m := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  choose u hu using fun j => toLLK_surj B (y j)
  have hy : y = Br.vecS B k u := funext fun j => (hu j).symm
  refine ⟨Submodule.Quotient.mk u, fun g => ?_⟩
  obtain ⟨g, rfl⟩ := (Br.ι_bijective B).2 g
  rw [← sub_eq_zero]
  apply GlobalTheory.CutTrivIne.eq_zero_of_phi B
  have h1 : Br.phi B k (c (Br.ι B g)) = Submodule.Quotient.mk ((Br.locM B M g).mulVec y - y) :=
    (congrFun hx g).symm
  rw [map_sub, h1, sub_eq_zero, hy, ← vecS_mulVec, ← map_sub]
  rfl
end GlobalTheory.Cut.ShaBound
