-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.ramEmb_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:15.607446+00:00
-- url     : https://prove2.me/submissions/ad0e69dd-e029-4f61-bde3-5bfe05aa4065

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
import Theorems.hex_aa.hex_21.Thm_GlobalTheory_Mem_DivModel_li_comp
import Theorems.hex_11.hex_43.Thm_GlobalTheory_Mem_DivModel_span_image_le
import Theorems.hex_59.hex_66.Thm_GlobalTheory_Mem_DivModel_mram_le_span
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {R : Ranks} {LL : Type} [Field LL] [NumberField LL] [StarRing LL] {embLL : LL →+* ℂ}
  {Pl : Rows.Places LL} {Tau : Type} [Fintype Tau] {hc : Tau → HCParam R}
  {C : ColumnChain R Tau hc} {A : ColumnsAtT R C} {P : PeriodMap R C}
  (M : MemberForms LL embLL Pl Tau hc C A P)
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution {ι : Type} [Fintype ι] (b : Module.Basis ι LL M.ramSub) :
    LinearIndependent ℂ (fun a => ramEmb M (b a)) ∧ Submodule.span ℂ (Set.range (fun a => ramEmb M (b a))) = ⊤ := by
  refine ⟨LinearIndependent.of_comp A.Mram.subtype
    (li_comp embLL (M.emb 0) (M.lat 0).b (M.emb_basis 0).1 M.ramSub.subtype Subtype.val_injective b), ?_⟩
  rw [eq_top_iff]
  rintro φ -
  have h1 : Submodule.span ℂ (M.emb 0 '' (M.ramSub : Set (M.lat 0).V)) ≤
      (Submodule.span ℂ (Set.range (fun a => ramEmb M (b a)))).map A.Mram.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ramEmb M ⟨x, hx⟩, span_image_le embLL (ramEmb M) b _, rfl⟩
  obtain ⟨y, hy, hy'⟩ := h1 (mram_le_span M φ.2)
  rwa [← Subtype.ext hy']
end GlobalTheory.Mem.DivModel
