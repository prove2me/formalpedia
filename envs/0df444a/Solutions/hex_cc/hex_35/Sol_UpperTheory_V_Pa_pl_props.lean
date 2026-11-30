-- Prove2me | solution 1 for UpperTheory.V.Pa.pl_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:50:57.33017+00:00
-- url     : https://prove2.me/submissions/89428289-5ded-4c97-b582-beb233f35b4a

import Definitions.hex_cb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_SecondSelmerSpanBoundAtAllLevels
import Definitions.hex_5a.hex_84.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ResNormal
import Mathlib
import Definitions.hex_a1.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SeparableMatrixStability_PlProps
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_0e.hex_58.Thm_UpperTheory_V_AlgebraTools_isProL_iff
import Theorems.hex_5e.hex_4c.Thm_UpperTheory_V_AlgebraTools_proLResOf_normal
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
private theorem mem_PL {l : ℕ} {Γ : Type} [Group Γ] [TopologicalSpace Γ] {H : Subgroup Γ} {x : Γ} :
    x ∈ PL l H ↔ ∀ U : OpenNormalSubgroup Γ, (∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U) → x ∈ U.toSubgroup := by
  simp only [PL, Subgroup.mem_iInf]
private theorem pq_iff (l : ℕ) (G : Type) [Group G] (N : Subgroup G) [N.Normal] :
    IsPGroup l (G ⧸ N) ↔ ∀ g : G, ∃ k : ℕ, g ^ l ^ k ∈ N := by
  refine ⟨fun h g => ?_, fun h x => ?_⟩
  · obtain ⟨k, hk⟩ := h (g : G ⧸ N)
    exact ⟨k, by rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hk⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := h g
    exact ⟨k, by rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]⟩
private theorem exists_core {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (K P : Subgroup Γ) [P.Normal] (hK : IsOpen (K : Set Γ)) (hP : P ≤ K) :
    ∃ U : OpenNormalSubgroup Γ, P ≤ U.toSubgroup ∧ U.toSubgroup ≤ K := by
  haveI : Finite (Γ ⧸ K) := K.quotient_finite_of_isOpen hK
  haveI : K.FiniteIndex := K.finiteIndex_of_finite_quotient
  have hKc : IsClosed (K : Set Γ) := OpenSubgroup.isClosed ⟨K, hK⟩
  have hCo : IsOpen (K.normalCore : Set Γ) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (K.normalCore_isClosed hKc)
  let C : OpenNormalSubgroup Γ :=
    { toOpenSubgroup := ⟨K.normalCore, hCo⟩
      isNormal' := K.normalCore_normal }
  exact ⟨C, Subgroup.normal_le_normalCore.mpr hP, K.normalCore_le⟩
end

set_option autoImplicit false
open IsLocalRing Matrix Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [TotallyDisconnectedSpace Γ] (H : Subgroup Γ) [H.Normal], IsOpen (H : Set Γ) → (PL l H).Normal ∧ IsClosed (PL l H : Set Γ) ∧ PL l H ≤ H ∧ (∀ U : OpenNormalSubgroup Γ, PL l H ≤ U.toSubgroup ↔ ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U) ∧ (PL l H = ⊥ ↔ IsProL l H) ∧ PL l H = proLResOf l H := by
  intro l _ Γ _ _ _ _ _ H _ hHo
  have hHc : IsClosed (H : Set Γ) := OpenSubgroup.isClosed ⟨H, hHo⟩
  have cond_le : ∀ U : OpenNormalSubgroup Γ, (∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U) →
      PL l H ≤ U.toSubgroup :=
    fun U hU x hx => mem_PL.mp hx U hU
  have hnorm : (PL l H).Normal :=
    ⟨fun x hx g => mem_PL.mpr fun U hU => U.isNormal'.conj_mem _ (mem_PL.mp hx U hU) g⟩
  have hclosed : IsClosed (PL l H : Set Γ) := by
    simp only [PL, Subgroup.coe_iInf]
    exact isClosed_iInter fun U => isClosed_iInter fun _ => U.toOpenSubgroup.isClosed
  let HU : OpenNormalSubgroup Γ := { toOpenSubgroup := ⟨H, hHo⟩, isNormal' := inferInstance }
  have hle : PL l H ≤ H := by
    have hc : ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ HU := by
      intro h hh
      refine ⟨0, ?_⟩
      rw [pow_zero, pow_one]
      exact hh
    exact cond_le HU hc
  obtain ⟨hPn, hPc, -, hPcond⟩ := proLResOf_normal l Γ H hHc
  have heq : PL l H = proLResOf l H := by
    haveI := hPn
    apply le_antisymm
    · intro x hx
      by_contra hxP
      have hsI := ProfiniteGrp.closedSubgroup_eq_sInf_open
        (⟨proLResOf l H, hPc⟩ : ClosedSubgroup Γ)
      have h2 : x ∉ ((⟨proLResOf l H, hPc⟩ : ClosedSubgroup Γ) : Subgroup Γ) := hxP
      rw [hsI, Subgroup.mem_sInf] at h2
      push_neg at h2
      obtain ⟨K, ⟨hKo, hPK⟩, hxK⟩ := h2
      obtain ⟨U, hPU, hUK⟩ := exists_core K (proLResOf l H) hKo hPK
      exact hxK (hUK (mem_PL.mp hx U (hPcond U hPU)))
    · rintro _ ⟨y, hy, rfl⟩
      rw [mem_PL]
      intro U hU
      let N : OpenNormalSubgroup H :=
        { toOpenSubgroup := ⟨U.toSubgroup.comap H.subtype,
            U.toOpenSubgroup.isOpen.preimage continuous_subtype_val⟩
          isNormal' := Subgroup.Normal.comap U.isNormal' _ }
      haveI : N.toSubgroup.Normal := N.isNormal'
      have hpg : IsPGroup l (H ⧸ N.toSubgroup) :=
        (pq_iff l H _).mpr fun g => hU g g.2
      exact mem_proLRes.mp hy N hpg
  have hiff : ∀ U : OpenNormalSubgroup Γ,
      PL l H ≤ U.toSubgroup ↔ ∀ h ∈ H, ∃ e : ℕ, h ^ l ^ e ∈ U := by
    intro U
    refine ⟨fun h => ?_, cond_le U⟩
    exact hPcond U (heq ▸ h)
  have hbot : PL l H = ⊥ ↔ IsProL l H := by
    rw [isProL_iff]
    constructor
    · intro hb N g
      let K : Subgroup Γ := N.toSubgroup.map H.subtype
      have hKo : IsOpen (K : Set Γ) := by
        rw [Subgroup.coe_map]
        exact hHo.isOpenMap_subtype_val _ N.toOpenSubgroup.isOpen
      obtain ⟨U, -, hUK⟩ := exists_core K ⊥ hKo bot_le
      obtain ⟨e, he⟩ := (hiff U).mp (by rw [hb]; exact bot_le) g g.2
      refine ⟨e, ?_⟩
      obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.mp (hUK he)
      have hy' : y = g ^ l ^ e := Subtype.ext hyg
      rw [← hy']
      exact hy
    · intro hP
      rw [eq_bot_iff]
      intro x hx
      rw [Subgroup.mem_bot]
      have key : ∀ W : OpenNormalSubgroup Γ, x ∈ W.toSubgroup := by
        intro W
        apply cond_le W _ hx
        intro h hh
        let N : OpenNormalSubgroup H :=
          { toOpenSubgroup := ⟨W.toSubgroup.comap H.subtype,
              W.toOpenSubgroup.isOpen.preimage continuous_subtype_val⟩
            isNormal' := Subgroup.Normal.comap W.isNormal' _ }
        obtain ⟨k, hk⟩ := hP N ⟨h, hh⟩
        exact ⟨k, hk⟩
      by_contra hne
      obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
        (isOpen_compl_singleton (x := x)) (by simpa [eq_comm] using hne)
      exact hU (key U) rfl
  exact ⟨hnorm, hclosed, hle, hiff, hbot, heq⟩
end UpperTheory.V.Pa
