-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.coc_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:47:44.221155+00:00
-- url     : https://prove2.me/submissions/132fb473-c42c-4d0c-ba31-c6f14b44e02b

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
import Theorems.hex_5a.hex_cf.Thm_Formalism_MainNotions_N_K_ShaT_coc_conj_cob
import Theorems.hex_b4.hex_e2.Thm_Formalism_MainNotions_N_K_ShaT_selZ_mem
import Theorems.hex_2d.hex_cd.Thm_Formalism_MainNotions_N_K_ShaT_mem_SS_iff
import Theorems.hex_a0.hex_f4.Thm_Formalism_MainNotions_N_K_idx_inj
import Theorems.hex_78.hex_9d.Thm_Formalism_MainNotions_N_K_plOf_idx
import Theorems.hex_91.hex_9d.Thm_Formalism_MainNotions_N_K_q_mem_plSet
import Theorems.hex_08.hex_f8.Thm_ReciprocityTheory_Gal_exists_smul_eq_of_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution (c : coZ1s (qzE i e)) (hx : Submodule.Quotient.mk c ∈ selZ i dc e)
    (v : (D.nd.ldat (D.nd.l i)).S) :
    ∃ m, ∀ h ∈ Dec (F := D.host.E) ((D.nd.ldat (D.nd.l i)).A v),
      (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) h = qzE i e h m - m := by
  have hvA : v.1 ∈ placesOver D.host.E (D.nd.l i) := (mem_SS_iff i v.1).1 v.2
  have hrc := (dc.cover v.1).2 hvA
  have hvP : v.1 ∈ plSet i dc := by
    rcases hrc with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hnq : idx i dc v.1 ∉ qsN i dc := by
    intro h
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 h
    have hqv := idx_inj i dc (q_mem_plSet i dc hq) hvP hqe
    exact D.nd.SQ_l i q (Or.inr hq) (hqv ▸ hvA)
  have hwP : idx i dc v.1 ∈ Pall i dc := by
    rcases hrc with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨v.1, h⟩, Finset.mem_univ _, rfl⟩)
  obtain ⟨-, -, -, hP⟩ := selZ_mem i dc e hx
  have h1 := hP _ hwP
  unfold Fsha at h1
  rw [if_neg hnq, Submodule.mem_bot] at h1
  obtain ⟨m0, hm0⟩ := (Submodule.Quotient.mk_eq_zero _).1 h1
  have hAw : Aw i dc (idx i dc v.1) = D.nd.plOm.1 v.1 := by unfold Aw; rw [plOf_idx i dc hvP]
  have hcob : ∀ k ∈ Dec (F := D.host.E) (D.nd.plOm.1 v.1),
      (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) k = qzE i e k m0 - m0 := by
    intro k hk
    have hkD : k ∈ decs D.host.E (Aw i dc) (idx i dc v.1) := by
      show k ∈ (Aw i dc (idx i dc v.1)).decompositionSubgroup D.host.E
      rw [hAw]; exact hk
    exact (congrFun hm0 ⟨k, hkD⟩).symm
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isPlaceOver (D.nd.plOm.2 v.1) ((D.nd.ldat (D.nd.l i)).hA v)
  refine ⟨qzE i e τ m0 - (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) τ, fun h hh => ?_⟩
  have hk : τ⁻¹ * h * τ ∈ Dec (F := D.host.E) (D.nd.plOm.1 v.1) := by
    show (τ⁻¹ * h * τ) • D.nd.plOm.1 v.1 = D.nd.plOm.1 v.1
    have hh' : h • ((D.nd.ldat (D.nd.l i)).A v) = (D.nd.ldat (D.nd.l i)).A v := hh
    rw [mul_smul, mul_smul, hτ, hh', ← hτ, inv_smul_smul]
  have e1 : h = τ * (τ⁻¹ * h * τ) * τ⁻¹ := by group
  rw [e1, coc_conj_cob (qzE i e) c τ _ m0 (hcob _ hk)]
end Formalism.MainNotions.N.K.ShaT
