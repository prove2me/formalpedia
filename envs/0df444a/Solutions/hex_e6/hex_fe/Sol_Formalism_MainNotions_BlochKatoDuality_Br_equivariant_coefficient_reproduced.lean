-- Prove2me | solution 1 for Formalism.MainNotions.BlochKatoDuality.Br.equivariant_coefficient_reproduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:51:37.411017+00:00
-- url     : https://prove2.me/submissions/9cc9d247-a34b-4f26-b365-db87819ec536

import Definitions.hex_eb.hex_bc.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoDuality
import Definitions.hex_3d.hex_ce.Def_Formalism_WachLatticeTwists_LatticeDualFibres_PropLocContOfLattices
import Definitions.hex_49.hex_2d.Def_Formalism_WeaklyAdmissibleFiltrations_PhtGalois
import Definitions.hex_e3.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamificationTwoAndConjugationAtQAndD
import Theorems.hex_62.hex_f1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_quotKO
import Theorems.hex_fa.hex_b1.Thm_Formalism_MainNotions_BlochKatoDuality_Br_length_quot_ne_top
import Theorems.hex_5b.hex_f0.Thm_Formalism_MainNotions_BlochKatoDuality_Br_finrank_lat
import Theorems.hex_27.hex_94.Thm_Formalism_MainNotions_BlochKatoDuality_Br_p_ne_zero
import Theorems.hex_e3.hex_b8.Thm_Formalism_MainNotions_BlochKatoDuality_Br_isDualLat1_flip
import Theorems.hex_6f.hex_06.Thm_Formalism_MainNotions_BlochKatoDuality_Br_push_mem_Z1D
import Theorems.hex_cc.hex_84.Thm_Formalism_MainNotions_BlochKatoDuality_Br_exists_pr
import Theorems.hex_ae.hex_4e.Thm_Formalism_MainNotions_BlochKatoDuality_Br_tors_range
import Theorems.hex_22.hex_3b.Thm_Formalism_MainNotions_BlochKatoDuality_Br_absorption_all
import Theorems.hex_04.hex_b0.Thm_Formalism_MainNotions_BlochKatoDuality_Br_mem_annih
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ae.hex_35.Thm_Formalism_NG_IdempotentNormalFormsRhoFacts_mem_annih
import Theorems.hex_b5.hex_26.Thm_Formalism_RepresentationBoundsCohomology_LOC_locQuotLen
import Theorems.hex_2b.hex_c8.Thm_Formalism_RepresentationBoundsCohomology_LOC_locTorsDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Module
open Formalism.NG (KO annih)
open Formalism Formalism.MainNotions Formalism.MainNotions.BlochKatoDuality
open Formalism.MainNotions.BlochKatoDuality.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR] [TopologicalSpace Qp]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O LL]
    [IsFractionRing O LL]
namespace Formalism.MainNotions.BlochKatoDuality.Br
theorem _root_.solution (hO : GoodO (Qp := Qp) LL O) (h1 : bkACore PD) (h2 : bkBCore PD)
    (h3 : LocalTateTopDegree PD) (h4 : cycIntCore PD) (h5 : TateFiniteness PD) (h6 : drDualCore PD)
    {V X U X' U' : GRep G Qp LL O} {χ : G →* LLˣ}
    {PX : X.V →ₗ[LL] X'.V →ₗ[LL] LL} {PU : U.V →ₗ[LL] U'.V →ₗ[LL] LL}
    {LT : Lattice (O := O) U.ρ} {LT' : Lattice (O := O) U'.ρ} {e : ℕ}
    (hH : Hyp PD V X U X' U' χ PX PU LT LT' e) :
    ∃ m k : ℕ, lenMod (spanPush PD X U LT) (HfD PD LT) = m ∧ lenOl PD (O := O) = k ∧
      m ≤ e * (finrank O ↥(latticeFiniteCohomology PD LT') + finrank O ↥LT.T) * k := by
  have hopen : IsOpen (Set.range (algebraMap O LL)) := hO.2.2.2.2
  have hU : IsDR PD U.ρ := hH.2.1
  have hTT' : IsDualLat1 PD LT LT' PU := hH.2.2.2.1
  obtain ⟨L1, hL1⟩ := h4 LL O hO
  have hflip : IsDualLat1 PD LT' LT PU.flip := isDualLat1_flip PD hTT'
  have hU' : IsDR PD U'.ρ := h6 LL O hO U U' PU hU hTT'.1
  obtain ⟨pr0, hpr0⟩ := exists_pr PD hopen hflip L1 hL1
  obtain ⟨τ⟩ := h3 LL O hO L1 hL1
  obtain ⟨κ⟩ := exists_quotKO O LL
  let ι : ReciprocityTheory.Def.H2 (repD L1) ⊤ ≃ₗ[O] KO O :=
    τ ≪≫ₗ (Submodule.quotEquivOfEq _ _ hL1 ≪≫ₗ κ)
  let pr : ↥(divisibleCocycles LT) →ₗ[O] LatticeCohomology LT' →ₗ[O] KO O := pr0.compr₂ ι.toLinearMap
  have hpr : ∀ (c : ↥(divisibleCocycles LT)) (d : ↥(latticeCocycles LT')), pr c (Submodule.Quotient.mk d) = 0 ↔
      CobO PD L1 (cupLD LT PU.flip (d : G → U'.V) (c : G → U.V ⧸ LT.T)) := by
    intro c d
    rw [← hpr0 c d]
    show ι (pr0 c (Submodule.Quotient.mk d)) = 0 ↔ _
    exact ι.map_eq_zero_iff
  have hbk := (h2 LL O hO L1 hL1 U' U LT' LT PU.flip hU' hflip).1
  have hann : annih pr (latticeFiniteCohomology PD LT') = (HfD PD LT).comap (divisibleCocycles LT).subtype := by
    ext c
    rw [mem_annih, Submodule.mem_comap, Submodule.subtype_apply, hbk c.1 c.2]
    constructor
    · intro h d hd
      exact (hpr c ⟨d, hd.1⟩).1 (h _ ⟨⟨d, hd.1⟩, hd, rfl⟩)
    · rintro h _ ⟨d, hd, rfl⟩
      exact (hpr c d).2 (h d.1 hd)
  set S := spanPush PD X U LT with hSdef
  set H := HfD PD LT with hHdef
  have hS : S ≤ divisibleCocycles LT := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨LY, φ, hφ, y, _, rfl⟩
    exact push_mem_Z1D hopen LY LT φ hφ y
  have hSk : ∀ s ∈ S, ((PD.p : O) ^ e) • s ∈ H := by
    intro s hs
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨LY, φ, hφ, y, hy, rfl⟩
      exact absorption_all PD hO h1 h2 h4 h6 hH LY φ hφ y hy
    · rw [smul_zero]; exact H.zero_mem
    · intro a b _ _ ha hb
      rw [smul_add]; exact H.add_mem ha hb
    · intro a b _ hb
      rw [smul_comm]; exact H.smul_mem a hb
  let S₀ : Submodule O ↥(divisibleCocycles LT) := S.comap (divisibleCocycles LT).subtype
  have hkill : ∀ s ∈ S₀, ((PD.p : O) ^ e) • s ∈ annih pr (latticeFiniteCohomology PD LT') := by
    intro s hs
    rw [hann]
    exact hSk s.1 hs
  have hle1 := Formalism.RepresentationBoundsCohomology.LOC.locTorsDual O ↥(divisibleCocycles LT) (LatticeCohomology LT') pr (latticeFiniteCohomology PD LT') S₀ ((PD.p : O) ^ e)
    hkill
  have : Module.Finite O (LatticeCohomology LT') := h5 LL O hO U' LT'
  have : IsNoetherian O (LatticeCohomology LT') := isNoetherian_of_isNoetherianRing_of_finite O _
  obtain ⟨N, δ, hδ⟩ := tors_range PD LT'
  have hle2 := Formalism.RepresentationBoundsCohomology.LOC.locQuotLen O ↥(latticeFiniteCohomology PD LT') (finrank O ↥LT'.T) N δ hδ PD.p e
  have hrk : finrank O ↥LT'.T = finrank O ↥LT.T := by
    rw [finrank_lat (LL := LL) LT'.T LT'.fg LT'.span, finrank_lat (LL := LL) LT.T LT.fg LT.span]
    exact hTT'.1.2.2.2.symm

  let incl : ↥S₀ →ₗ[O] ↥(S ⊔ H) :=
    LinearMap.codRestrict (S ⊔ H) ((divisibleCocycles LT).subtype ∘ₗ S₀.subtype)
      (fun s => Submodule.mem_sup_left s.2)
  have hincl : (annih pr (latticeFiniteCohomology PD LT')).comap S₀.subtype ≤
      (H.comap (S ⊔ H).subtype).comap incl := by
    intro s hs
    rw [hann] at hs
    exact hs
  have hsurj : Function.Surjective (Submodule.mapQ _ _ incl hincl) := by
    intro x
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨s, hs, h, hh, rfl⟩ := Submodule.mem_sup.1 hx
    refine ⟨Submodule.Quotient.mk ⟨⟨s, hS hs⟩, hs⟩, ?_⟩
    rw [Submodule.mapQ_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    show s - (s + h) ∈ H
    rw [sub_add_cancel_left]
    exact H.neg_mem hh
  have hle0 : lenMod S H ≤ _ := Module.length_le_of_surjective _ hsurj
  have hk : lenOl PD (O := O) ≠ ⊤ := length_quot_ne_top _ (p_ne_zero PD LL)
  obtain ⟨k, hk'⟩ := ENat.ne_top_iff_exists.1 hk
  have hfin : lenMod S H ≤ ((finrank O ↥(latticeFiniteCohomology PD LT') + finrank O ↥LT.T : ℕ) : ℕ∞) *
      ((e : ℕ∞) * (k : ℕ∞)) := by
    refine (hle0.trans hle1).trans ?_
    rw [hrk] at hle2
    rw [hk']
    exact hle2
  have hm : lenMod S H ≠ ⊤ := by
    intro h
    rw [h] at hfin
    exact absurd (top_le_iff.1 hfin) (by exact_mod_cast ENat.natCast_ne_top _)
  obtain ⟨m, hm'⟩ := ENat.ne_top_iff_exists.1 hm
  refine ⟨m, k, hm'.symm, hk'.symm, ?_⟩
  rw [← hm'] at hfin
  have : m ≤ (finrank O ↥(latticeFiniteCohomology PD LT') + finrank O ↥LT.T) * (e * k) := by exact_mod_cast hfin
  calc m ≤ _ := this
    _ = _ := by ring
end Formalism.MainNotions.BlochKatoDuality.Br
