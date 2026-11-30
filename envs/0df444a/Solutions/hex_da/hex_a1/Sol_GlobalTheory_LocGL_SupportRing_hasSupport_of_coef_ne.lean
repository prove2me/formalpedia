-- Prove2me | solution 1 for GlobalTheory.LocGL.SupportRing.hasSupport_of_coef_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:03.492506+00:00
-- url     : https://prove2.me/submissions/ef6dffc7-7729-48aa-a476-6c41d6700e3d

import Mathlib
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Theorems.hex_a6.hex_fc.Thm_GlobalTheory_LocGL_SupportRing_isSubquotient_of_clsGL_ne
import Theorems.hex_80.hex_6e.Thm_GlobalTheory_LocGL_SupportRing_pc_map
import Theorems.hex_1a.hex_64.Thm_GlobalTheory_LocGL_SupportRing_prodIrr_cls
import Theorems.hex_0d.hex_68.Thm_GlobalTheory_LocGL_hasSupport_of_isSubquotient
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.SupportRing
open GlobalTheory.SmGL.MultiIrr GlobalTheory.JHMult
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.LocGL.SupportRing
theorem _root_.solution (hΨ : IsProductIso k Ψ) {N : ℕ} {π : Representation ℂ (GL (Fin N) k) V}
    {s : Multiset (IrrGL k)} (hc : ∀ y ∈ s, y.IsCusp) (hs : IsSmooth π) (hi : π.IsIrreducible)
    (h : Ψ.symm (pc Ψ s) (IrrGL.of π hs hi) ≠ 0) : HasSupport π s := by
  obtain ⟨c, x, rfl⟩ : ∃ (c : ℕ) (x : Fin c → IrrGL k), Finset.univ.val.map x = s :=
    ⟨s.toList.length, s.toList.get, by
      rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
  obtain ⟨hp, ep⟩ := prodIrr_cls hΨ x rfl
  rw [pc_map, ← ep, Ψ.symm_apply_apply] at h
  have hN : N = ∑ a, (x a).1 := by
    by_contra hne
    refine h ?_
    rw [clsGL, Finsupp.mapDomain_notin_range]
    rintro ⟨c', h'⟩
    exact hne (congrArg Sigma.fst h').symm
  subst hN
  exact hasSupport_of_isSubquotient hi (fun a => hc _ (Multiset.mem_map_of_mem _ (Finset.mem_univ a)))
    (isSubquotient_of_clsGL_ne hp hs hi h)
end GlobalTheory.LocGL.SupportRing
