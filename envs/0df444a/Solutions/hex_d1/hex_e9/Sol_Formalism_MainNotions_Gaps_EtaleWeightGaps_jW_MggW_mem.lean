-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.jW_MggW_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:19.33313+00:00
-- url     : https://prove2.me/submissions/cf33ab4d-0fb7-477e-b7e0-cadbdabacaf7

import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
import Definitions.hex_c3.hex_a2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsIrreducibleLocToCompl
import Definitions.hex_4c.hex_09.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IteratedWeightAtVanishingOrder
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
import Definitions.hex_3a.hex_63.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IsLatticeOfAdmissible
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Definitions.hex_d5.hex_da.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_JWMggWMem
import Theorems.hex_e8.hex_dd.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_Msup_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_af.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_NovK_eq
import Theorems.hex_f5.hex_86.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_span_subtype_iff
import Theorems.hex_2f.hex_77.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_secPow_mul_mem_upO
import Theorems.hex_44.hex_2c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_span_jW_inW
import Theorems.hex_c2.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_mono
import Theorems.hex_9a.hex_2a.Thm_Formalism_MainNotions_Gaps_T0_emb_mono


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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO))
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (S : Scal B) (CRm c : ℝ)
    (hΘM : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T))
    (hw : ∀ k, G.w k ∈ X.WWc S.sW wL) (hth' : ∀ i, G.th' i ∈ X.Thc S.sF wF)
    (hth0 : ∀ k, G.th0 k ∈ X.Thc S.s0 (X.wF0 wL wF)) (hal : ∀ k, ∑ i, G.alz k i = a0 D j T)
    (hCM : Submodule.span (Kp X la G.N) ((fun F => emb X la G.N (X.inc (addL wF wL T) F)) ''
        (WeightFamilies.MggK B CRm T c j (addL wF wL T) : Set (B.Cusp j (addL wF wL T)))) ≤
      Submodule.span (Kp X la G.N)
        ({v | ∃ (al : Fin (WeightFamilies.dimY D j) → ℕ) (i : Fin G.del), ∑ i, al i < a0 D j T ∧
            v = secPow X la G.w al * sec X la G.w 0 ^ (T - ∑ i, al i) * emb X la G.N (X.inc wF (G.th' i))} ∪
         Set.range (zK G la)))
    (x : ↥(T0.WL X (addL wF wL T) la)) (hx : x ∈ MggW X la (addL wF wL T) CRm T c) :
    jW X la G.N (addL wF wL T) x ∈ NovK G la := by
  have hle : X.emb (addL wF wL T) (MggO B CRm T c j (addL wF wL T)) ≤ X.Msup (addL wF wL T) :=
    T0.emb_mono X _ inf_le_left
  have h1 : jW X la G.N (addL wF wL T) x ∈ Submodule.span (Op X la G.N) (jW X la G.N (addL wF wL T) ''
      (MggW X la (addL wF wL T) CRm T c : Set ↥(T0.WL X (addL wF wL T) la))) := Submodule.subset_span ⟨x, hx, rfl⟩
  unfold MggW at h1
  rw [span_jW_inW X la G.N _ _ hle] at h1
  have h2 : Submodule.span (Op X la G.N) {f : ↥(Vw X la G.N (addL wF wL T)) |
      ∃ F ∈ X.emb (addL wF wL T) (MggO B CRm T c j (addL wF wL T)), (f : Rp X la G.N) = emb X la G.N F} ≤
      (NovK G la).restrictScalars (Op X la G.N) := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨_, ⟨F, hF, rfl⟩, hf⟩
    show f ∈ NovK G la
    rw [NovK_eq, ZK, ← Submodule.span_union, mem_span_subtype_iff (R := Kp X la G.N) (Vw X la G.N (addL wF wL T))]
    have h3 : (f : Rp X la G.N) ∈ Submodule.span (Kp X la G.N) ((fun F => emb X la G.N (X.inc (addL wF wL T) F)) ''
        (WeightFamilies.MggK B CRm T c j (addL wF wL T) : Set (B.Cusp j (addL wF wL T)))) :=
      Submodule.subset_span ⟨F, hF.2, hf.symm⟩
    refine Submodule.span_mono ?_ (hCM h3)
    rintro v (⟨al, i, hal', rfl⟩ | ⟨k, rfl⟩)
    · have hle' : ∑ i, al i ≤ T := le_trans hal'.le (Nat.sub_le _ _)
      have hm := upO_Msup_le la G.N (addL wF wL T) (upO_mono la G.N hΘM (upO_mono la G.N (le_sup_of_le_left le_sup_left)
        (secPow_mul_mem_upO la G.w hw al hle' (A := X.emb wF (X.Thc S.sF wF)) ⟨G.th' i, hth' i, rfl⟩)))
      exact ⟨⟨_, hm⟩, Or.inl ⟨al, i, hal', rfl⟩, rfl⟩
    · have h := secPow_mul_mem_upO la G.w hw (G.alz k) (n := a0 D j T) (hal k).le
        (A := X.emb (X.wF0 wL wF) (X.Thc S.s0 (X.wF0 wL wF))) ⟨G.th0 k, hth0 k, rfl⟩
      rw [hal k, Nat.sub_self, pow_zero, mul_one] at h
      have hm := upO_Msup_le la G.N (addL wF wL T) (upO_mono la G.N hΘM
        (upO_mono la G.N (le_sup_of_le_left le_sup_right) h))
      exact ⟨⟨_, hm⟩, Or.inr ⟨k, rfl⟩, rfl⟩
  exact h2 h1
end Formalism.MainNotions.Gaps.EtaleWeightGaps
