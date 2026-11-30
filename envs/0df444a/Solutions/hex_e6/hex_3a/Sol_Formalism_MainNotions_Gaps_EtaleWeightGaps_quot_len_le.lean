-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.quot_len_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:37.246245+00:00
-- url     : https://prove2.me/submissions/dd51d382-d5b9-489f-82aa-b36d4e4fa1c3

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Theorems.hex_af.hex_20.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_length_le_length_localized
import Theorems.hex_74.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_MW_eq_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_08.hex_a1.Thm_Formalism_MainNotions_Gaps_T0_LocDat_InTie_toW
import Theorems.hex_b2.hex_3c.Thm_Formalism_MainNotions_Gaps_T0_LocDat_Ok_toW


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (ka : WeightFamilies.Wt D j)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (CRm T c : ℝ) {n : ℕ} (th : Fin n → B.Mlat j ka) :
    Module.length (X.Ol la) (↥(T0.MW X ka la) ⧸ (MggW X la ka CRm T c ⊔
        Submodule.span (X.Ol la) (Set.range fun i => toW X la ka (th i))).comap (T0.MW X ka la).subtype) ≤
      WeightFamilies.lenAt B la (WeightFamilies.Qm B CRm T c j ka ⧸ Submodule.span (𝓞 B.KO)
        (Set.range fun i => (Submodule.Quotient.mk (th i) : WeightFamilies.Qm B CRm T c j ka))) := by
  set S₁ : Submodule (X.Ol la) ↥(T0.MW X ka la) := (MggW X la ka CRm T c ⊔
    Submodule.span (X.Ol la) (Set.range fun i => toW X la ka (th i))).comap (T0.MW X ka la).subtype with hS₁
  let g0 : B.Mlat j ka →ₛₗ[algebraMap (𝓞 B.KO) (X.Ol la)] (↥(T0.MW X ka la) ⧸ S₁) := S₁.mkQ.comp (toWl X la ka)
  have hk : WeightFamilies.MggIn B CRm T c j ka ≤ LinearMap.ker g0 := by
    intro F hF
    rw [LinearMap.mem_ker]
    show S₁.mkQ _ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_sup_left ?_
    show X.bc la (X.inc ka F) ∈ X.loc la (X.emb ka (MggO B CRm T c j ka))
    exact Submodule.subset_span ⟨X.inc ka F, ⟨F, ⟨F.2, hF⟩, rfl⟩, rfl⟩
  let g1 : WeightFamilies.Qm B CRm T c j ka →ₛₗ[algebraMap (𝓞 B.KO) (X.Ol la)] (↥(T0.MW X ka la) ⧸ S₁) :=
    (WeightFamilies.MggIn B CRm T c j ka).liftQ g0 hk
  have hk1 : Submodule.span (𝓞 B.KO)
      (Set.range fun i => (Submodule.Quotient.mk (th i) : WeightFamilies.Qm B CRm T c j ka)) ≤ LinearMap.ker g1 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    show g1 _ = 0
    show S₁.mkQ _ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  unfold WeightFamilies.lenAt
  refine length_le_length_localized B.KO la (Submodule.liftQ _ g1 hk1) ?_
  have key : ∀ y (_ : y ∈ Submodule.span (X.Ol la) (Set.range (toW X la ka))) (hy : y ∈ T0.MW X ka la),
      (Submodule.Quotient.mk ⟨y, hy⟩ : ↥(T0.MW X ka la) ⧸ S₁) ∈
        Submodule.span (X.Ol la) (Set.range (Submodule.liftQ _ g1 hk1)) := by
    intro y hy'
    induction hy' using Submodule.span_induction with
    | mem y h =>
      obtain ⟨F, rfl⟩ := h
      intro hy
      exact Submodule.subset_span ⟨Submodule.Quotient.mk (Submodule.Quotient.mk F), rfl⟩
    | zero => intro hy; exact Submodule.zero_mem _
    | add a b ha hb iha ihb =>
      intro hy
      exact Submodule.add_mem _ (iha (MW_eq_span X la ka ▸ ha)) (ihb (MW_eq_span X la ka ▸ hb))
    | smul r a ha ih =>
      intro hy
      exact Submodule.smul_mem _ r (ih (MW_eq_span X la ka ▸ ha))
  rw [eq_top_iff]
  rintro z -
  obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact key y (MW_eq_span X la ka ▸ hy) hy
end Formalism.MainNotions.Gaps.EtaleWeightGaps
