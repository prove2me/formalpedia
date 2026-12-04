-- Prove2me | solution 1 for PositivityTheory.KCo.exists_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:42:15.368096+00:00
-- url     : https://prove2.me/submissions/9c6f9674-f5cd-4f46-819b-e90b51a8c3af

import Definitions.hex_0b.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KdExistsInv
import Definitions.hex_e8.hex_64.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_EqZeroOfLocW
import Theorems.hex_fa.hex_0d.Thm_PositivityTheory_KCo_locW_smul
import Theorems.hex_38.hex_38.Thm_PositivityTheory_KCo_locW_add
import Theorems.hex_95.hex_38.Thm_PositivityTheory_KCo_eq_zero_of_locW
import Theorems.hex_99.hex_b2.Thm_PositivityTheory_KCo_ev_dot
import Theorems.hex_ad.hex_a0.Thm_PositivityTheory_KCo_coord_add
import Theorems.hex_09.hex_3f.Thm_PositivityTheory_KCo_coord_smul
import Theorems.hex_5a.hex_f7.Thm_PositivityTheory_KCo_exists_coord
import Theorems.hex_75.hex_20.Thm_PositivityTheory_KCo_coord_inj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_4f.hex_61.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_map
import Theorems.hex_30.hex_1d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeilTensorModels_At_kd_sub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_76.hex_eb.Thm_PositivityTheory_KCo_at_sgl_smul
import Theorems.hex_45.hex_24.Thm_PositivityTheory_KCo_ev_sgl
import Theorems.hex_e1.hex_b4.Thm_PositivityTheory_KCo_symp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SplitFlip Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
  {t : E →ₐ[F] Fv F v} {sec : Fv F v × Fv F v → AE F E} {α β κ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype κ] {JA : Matrix α α (AE F E)} {JB : Matrix β β (AE F E)} {ψ : AddChar (AF F) ℂ}
namespace PositivityTheory.KCo
theorem _root_.solution (h : IsSec σ t sec) (hG : Grams σ t JA JB) (d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ) :
    ∃ e : ((α × β → Fv F v) × (α × β → Fv F v)) ≃ₗ[Fv F v] ((κ → Fv F v) × (κ → Fv F v)),
      (∀ w w', (e w).1 ⬝ᵥ (e w').2 - (e w').1 ⬝ᵥ (e w).2 = w.1 ⬝ᵥ w'.2 - w'.1 ⬝ᵥ w.2) ∧
      ∀ u, e (coord σ t JA JB u) = locW v (d.e u) := by
  choose s hs1 hs2 _ using exists_coord h hG
  have key : ∀ u, locW v (d.e (s (coord σ t JA JB u))) = locW v (d.e u) := fun u => by
    have : s (coord σ t JA JB u) = sgl v 1 • u := by
      refine sub_eq_zero.1 (coord_inj h hG ((hs1 _).kd_sub (at_sgl_smul _ _)) ?_)
      rw [sub_eq_add_neg, ← neg_smul, coord_add, coord_smul h, hs2, map_neg, ev_sgl, neg_smul, one_smul, add_neg_cancel]
    rw [this, map_smul, locW_smul, ev_sgl, one_smul]
  let f : ((α × β → Fv F v) × (α × β → Fv F v)) →ₗ[Fv F v] ((κ → Fv F v) × (κ → Fv F v)) :=
    { toFun := fun w => locW v (d.e (s w))
      map_add' := fun w w' => by rw [← locW_add, ← map_add, ← key (s w + s w'), coord_add, hs2, hs2]
      map_smul' := fun a w => by
        have := key (sgl v a • s w)
        rw [coord_smul h, hs2, ev_sgl, map_smul, locW_smul, ev_sgl] at this
        exact this }
  have hb : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun w hw => ?_, fun w => ?_⟩
    · have h1 : s w = 0 := d.e.map_eq_zero_iff.1 (eq_zero_of_locW ((hs1 w).kd_map d.e.toLinearMap) hw)
      rw [← hs2 w, h1, ← zero_smul (AF F) (0 : Matrix α β (AE F E)), coord_smul h, map_zero, zero_smul]
    · refine ⟨coord σ t JA JB (d.e.symm (fun i => sgl v (w.1 i), fun i => sgl v (w.2 i))), (key _).trans ?_⟩
      rw [LinearEquiv.apply_symm_apply]
      exact Prod.ext (funext fun i => ev_sgl _) (funext fun i => ev_sgl _)
  refine ⟨LinearEquiv.ofBijective f hb, fun w w' => ?_, key⟩
  have := congrArg (evFin F v) ((d.form (s w) (s w')).symm.trans (symp_eq h hG (hs1 w) (s w')))
  rwa [ev_sgl, hs2, hs2, map_sub, ev_dot, ev_dot] at this
end PositivityTheory.KCo
