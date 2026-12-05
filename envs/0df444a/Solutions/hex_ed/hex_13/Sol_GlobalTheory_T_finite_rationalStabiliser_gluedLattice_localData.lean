-- Prove2me | solution 1 for GlobalTheory.T.finite_rationalStabiliser_gluedLattice_localData
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:33:13.75545+00:00
-- url     : https://prove2.me/submissions/1dc1801e-bb08-4f1c-96ee-ba07bb0334bc

import Mathlib
import Definitions.hex_f0.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalStabiliserGluedLatticeLocalData
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_b8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteRationalStabiliserGluedLatticeLocalDataStatement
import Theorems.hex_d1.hex_09.Thm_Formalism_HC_HostAx_conjE_apply
import Theorems.hex_63.hex_87.Thm_Formalism_L2_SG_GoodFamilyMass_lset_term
import Theorems.hex_b1.hex_02.Thm_Formalism_L2_SG_Pf_Cnt_DualityBasisChange_locGlobIntE
import Theorems.hex_2b.hex_c7.Thm_Formalism_L2_SG_Pf_LocFacts_localForm_add_right
import Theorems.hex_a4.hex_d5.Thm_Formalism_L2_SG_Pf_LocFacts_localForm_smul_right
import Theorems.hex_85.hex_3c.Thm_GlobalTheory_StabFin_finite_of_fix
import Theorems.hex_70.hex_60.Thm_GlobalTheory_StabYFin_fg_of_int
import Theorems.hex_c6.hex_ab.Thm_GlobalTheory_StabYFin_pos_compl
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open NumberField Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition
open scoped Pointwise
namespace Formalism.BasicNotions.Examples₂
section Generic
variable {R : Ranks} (H : Host R)
end Generic
end Formalism.BasicNotions.Examples₂
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
noncomputable section
open scoped Classical BigOperators
namespace Formalism.L2.SG.TermLoc
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
end Formalism.L2.SG.TermLoc
end
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StabYFin
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
theorem baseChange_mem_perp_sup (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (Tn T'n : ℕ)
    (F : LFlag (VS D) D.R.rS (Tn : D.host.E)) (F' : LFlag (VS D) D.R.rS (T'n : D.host.E))
    (hB : Based Z FP Tn T'n F F') (p : PlF D) (w : (VS D).V) (hw : w ∈ orth (VS D) (Xplus F ⊔ Xplus F')) :
    baseChange₂ D p w ∈ (locH Z p).perp ((locH Z p).X (FP p).A.f) := by
  intro x hx
  have hU : ∀ a : Fin D.R.rS, (VS D).hT (frame F a.castSucc) w = 0 := by
    intro a
    have hmem : frame F a.castSucc ∈ Xplus F ⊔ Xplus F' := by
      apply Submodule.mem_sup_left
      show F.fl.fvec a.castSucc ∈ F.fl.X ⊔ _
      apply Submodule.mem_sup_left
      simp only [FlagG.fvec, Fin.snoc_castSucc]
      exact Submodule.subset_span ⟨a, rfl⟩
    have := (Submodule.mem_iInf _).1 hw (frame F a.castSucc)
    exact (Submodule.mem_iInf _).1 this hmem
  have hX : (locH Z p).X (FP p).A.f = Submodule.span (D.s.atP p).Ep
      (Set.range fun a : Fin D.R.rS => frFac Z.δ p a.castSucc • baseChange₂ D p (frame F a.castSucc)) := by
    rw [show (locH Z p).X (FP p).A.f = Submodule.span (D.s.atP p).Ep (Set.range fun a : Fin D.R.rS => (FP p).A.f a.castSucc) from rfl,
      (hB p).1]
  rw [hX] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    show LocFacts₂ Z.M p (baseChange₂ D p w) (frFac Z.δ p a.castSucc • baseChange₂ D p (frame F a.castSucc)) = 0
    rw [LocFacts.localForm_smul_right, baseChangeAt_form Z.M p (Z.hcj p), brS, hU a, map_zero, mul_zero]
  | zero =>
    show LocFacts₂ Z.M p (baseChange₂ D p w) 0 = 0
    have := LocFacts.localForm_smul_right Z p 0 (baseChange₂ D p w) 0
    rw [zero_smul] at this
    rw [this, map_zero, zero_mul]
  | add x y _ _ hx hy =>
    show LocFacts₂ Z.M p (baseChange₂ D p w) (x + y) = 0
    rw [LocFacts.localForm_add_right]
    exact (congrArg₂ (· + ·) hx hy).trans (add_zero 0)
  | smul c x _ hx =>
    show LocFacts₂ Z.M p (baseChange₂ D p w) (c • x) = 0
    rw [LocFacts.localForm_smul_right]
    exact (congrArg _ hx).trans (mul_zero _)
end GlobalTheory.StabYFin
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StabYFin
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
theorem span_top_of_mul {E V : Type} [Field E] [NumberField E] [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V] (N : Submodule (𝓞 E) V)
    (h : ∀ v : V, ∃ d : 𝓞 E, d ≠ 0 ∧ d • v ∈ N) : Submodule.span E (N : Set V) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  obtain ⟨d, hd0, hd⟩ := h v
  have := Submodule.smul_mem (Submodule.span E (N : Set V)) (algebraMap (𝓞 E) E d)⁻¹
    (Submodule.subset_span hd)
  rwa [← algebraMap_smul E d v, inv_smul_smul₀
    ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 E) E)).mpr hd0)] at this
end GlobalTheory.StabYFin
end
section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.StabYFin
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt
set_option maxHeartbeats 1000000
theorem stabY_finite : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (u u' : D.what₂.Word) (F G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D)) (d0 : Dat Z FP), 4 * D.R.rS + 7 ≤ D.R.k → BaseOK (Tu D u) (Tu D u') F F' P d0 → StdOff Z P F G F' G' → TotPos (Gval F F') → ∀ (Λ : LV D) (y : Dat Z FP), Λ ∈ Formalism.L2.SG.Pf.Cnt.GlueSet (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') (Formalism.L2.SG.Pf.Cnt.MMof D G.fl G') → Λ ∈ globSet G G' y → (stabY F F' y).Finite := by
  intro D Z FP u u' F G F' G' P d0 _hk hB _hS hTP Λ y _hGl hΛ
  have hBased : Based Z FP (Tu D u) (Tu D u') F F' := hB.1
  set U : Submodule D.host.E (VS D).V := Xplus F ⊔ Xplus F' with hUdef
  set W : Submodule D.host.E (VS D).V := orth (VS D) U with hWdef
  have hpos : ∀ x ∈ W, x ≠ 0 → 0 < Algebra.trace ℚ D.host.E ((VS D).hT x x) := pos_compl D u u' F F' hTP
  have memW : ∀ v, v ∈ W ↔ ∀ x ∈ U, (VS D).hT x v = 0 := fun v => by
    simp [hWdef, orth, Submodule.mem_iInf]

  have hdisj : U ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxU, hxW⟩
    by_contra hx0
    have := hpos x hxW hx0
    rw [(memW x).1 hxW x hxU] at this
    simp at this
  have hsup : U ⊔ W = ⊤ := by
    let b := Module.finBasis D.host.E U
    let φ : (VS D).V →ₗ[D.host.E] (Fin (Module.finrank D.host.E U) → D.host.E) :=
      LinearMap.pi fun i => (VS D).hT (b i : (VS D).V)
    have hker : LinearMap.ker φ ≤ W := by
      intro y hy
      rw [memW]
      intro x hx
      have hy' : ∀ i, (VS D).hT (b i : (VS D).V) y = 0 := fun i => congrFun (LinearMap.mem_ker.1 hy) i
      have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • (b i : (VS D).V) := by
        have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at this
        simp only [Submodule.coe_smul] at this
        exact this.symm
      rw [hx', map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, hy' i, smul_zero]
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 : Module.finrank D.host.E (LinearMap.range φ) ≤ Module.finrank D.host.E U := by
      refine (Submodule.finrank_le _).trans ?_
      simp
    have h3 := Submodule.finrank_mono hker
    have h4 := Submodule.finrank_sup_add_finrank_inf_eq U W
    rw [hdisj, finrank_bot] at h4
    apply Submodule.eq_top_of_finrank_eq
    have h5 := Submodule.finrank_le (U ⊔ W)
    omega
  have hΛlat : Submodule.IsLattice D.host.E Λ := hΛ.1
  have hmul : ∀ v : (VS D).V, ∃ d : 𝓞 D.host.E, d ≠ 0 ∧ d • v ∈ Λ := fun v => by
    have hv : v ∈ Submodule.span D.host.E (Λ : Set (VS D).V) := by rw [hΛlat.span_eq_top]; trivial
    obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors (𝓞 D.host.E)) D.host.E _ v hv
    rw [Submodule.span_eq] at ht
    exact ⟨t, nonZeroDivisors.ne_zero t.2, ht⟩

  let ΛW : LV D := Λ ⊓ W.restrictScalars (𝓞 D.host.E)
  let ΛU : LV D := Λ ⊓ U.restrictScalars (𝓞 D.host.E)
  have hmul2 : ∀ v : (VS D).V, ∃ d : 𝓞 D.host.E, d ≠ 0 ∧ d • v ∈ ΛW ⊔ ΛU := by
    intro v
    have hv : v ∈ U ⊔ W := by rw [hsup]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨d1, hd1, ha1⟩ := hmul a
    obtain ⟨d2, hd2, hb2⟩ := hmul b
    refine ⟨d1 * d2, mul_ne_zero hd1 hd2, ?_⟩
    rw [smul_add]
    refine add_mem (Submodule.mem_sup_right ⟨?_, ?_⟩) (Submodule.mem_sup_left ⟨?_, ?_⟩)
    · rw [mul_comm, mul_smul]; exact Λ.smul_mem d2 ha1
    · exact U.smul_of_tower_mem _ ha
    · rw [mul_smul]; exact Λ.smul_mem d1 hb2
    · exact W.smul_of_tower_mem _ hb

  let Θs : Set (VS D).V := {w | ∃ hw : w ∈ W, ∀ p, (locH Z p).mkW (FP p).A.f
    ⟨baseChange₂ D p w, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p w hw⟩ ∈ (y p).L}
  have hΛW : ∀ w ∈ Λ, w ∈ W → w ∈ Θs := by
    intro w hwΛ hw
    refine ⟨hw, fun p => ?_⟩
    refine ((Formalism.L2.SG.GoodFamilyMass.lset_term (hΛ.2 p).1).1 _).2 ?_
    exact ⟨⟨baseChange₂ D p w, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p w hw⟩, Submodule.subset_span ⟨w, hwΛ, rfl⟩, rfl⟩
  have hint : ∀ w ∈ Θs, ∀ l ∈ Λ, l ∈ W → (VS D).hT l w ∈ (1 : Submodule (𝓞 D.host.E) D.host.E) := by
    rintro w ⟨hw, hwL⟩ l hlΛ hl
    have hlL := (hΛW l hlΛ hl).2
    refine DualityBasisChange.locGlobIntE D _ fun p => ?_
    have hf := baseChangeAt_form Z.M p (Z.hcj p) w l
    rw [brS] at hf
    rw [← hf, ← (Z.agree p).2.2.2.1]
    exact (((y p).hL.2.1 ⟨baseChange₂ D p w, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p w hw⟩).1 (hwL p))
      ⟨baseChange₂ D p l, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p l hl⟩ (hlL p)
  let Θ : LV D := Submodule.span (𝓞 D.host.E) Θs

  have hΛ1fg : (ΛW ⊔ ΛU).FG := (hΛlat.fg.of_le inf_le_left).sup (hΛlat.fg.of_le inf_le_left)
  obtain ⟨s, hs⟩ := hΛ1fg
  have hsE : Submodule.span D.host.E (s : Set (VS D).V) = ⊤ := by
    rw [← Submodule.span_span_of_tower (𝓞 D.host.E) D.host.E, hs]
    exact span_top_of_mul _ hmul2
  have hΘfg : Θ.FG := by
    refine fg_of_int (VS D).hT (VS D).nondeg s hsE Θ fun w hwΘ l hl => ?_
    have hl1 : l ∈ ΛW ⊔ ΛU := hs ▸ Submodule.subset_span hl
    induction hwΘ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hl1
      rw [map_add, LinearMap.add_apply]
      refine add_mem (hint w hw a ha.1 ha.2) ?_
      rw [(memW w).1 hw.1 b hb.2]
      exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
    | smul o a _ ha =>
      rw [← algebraMap_smul D.host.E o a, map_smul, smul_eq_mul]
      exact Submodule.mul_mem_mul (Submodule.mem_one.2 ⟨o, rfl⟩) ha |> fun h => by simpa using h

  let Λ₀ : LV D := Θ ⊔ ΛU
  have hΛ₀ : Submodule.IsLattice D.host.E Λ₀ := by
    refine ⟨hΘfg.sup (hΛlat.fg.of_le inf_le_left), span_top_of_mul _ fun v => ?_⟩
    obtain ⟨d, hd0, hd⟩ := hmul2 v
    have hle : ΛW ⊔ ΛU ≤ Λ₀ :=
      sup_le (fun x hx => Submodule.mem_sup_left (Submodule.subset_span (hΛW x hx.1 hx.2))) le_sup_right
    exact ⟨d, hd0, hle hd⟩
  refine (GlobalTheory.StabFin.finite_of_fix (VS D).hT U hpos Λ₀ hΛ₀).subset ?_
  rintro h ⟨hh, hm⟩

  have hfixU : ∀ x ∈ U, h x = x := by
    have key : ∀ {T0 : D.host.E} (G0 : LFlag (VS D) D.R.rS T0), (∀ a, h (frame G0 a) = frame G0 a) →
        Xplus G0 ≤ LinearMap.ker ((h : (VS D).V →ₗ[D.host.E] (VS D).V) - LinearMap.id) := by
      intro T0 G0 hG
      have he : ∀ i, h (G0.fl.e i) = G0.fl.e i := fun i => by
        have := hG (Fin.castSucc i)
        simpa [frame, FlagG.fvec] using this
      have hz : h G0.fl.z = G0.fl.z := by
        have := hG (Fin.last _)
        simpa [frame, FlagG.fvec] using this
      show Submodule.span D.host.E (Set.range G0.fl.e) ⊔ Submodule.span D.host.E {G0.fl.z} ≤ _
      refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨i, rfl⟩
        simp [he i]
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        simp [hz]
    intro x hx
    have := (sup_le (key F hh.2.1) (key F' hh.2.2)) hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
    exact this
  have hWiff : ∀ v, h v ∈ W ↔ v ∈ W := by
    intro v
    rw [memW, memW]
    refine forall₂_congr fun x hx => ?_
    conv_lhs => rw [← hfixU x hx]
    rw [hh.1 x v]
  have hΘiff : ∀ v, h v ∈ Θs ↔ v ∈ Θs := by
    intro v
    constructor
    · rintro ⟨hw', hL'⟩
      have hw := (hWiff v).1 hw'
      refine ⟨hw, fun p => ?_⟩
      obtain ⟨g', hE, hMv⟩ := hm p
      exact (hMv.1 ⟨baseChange₂ D p v, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p v hw⟩
        ⟨baseChange₂ D p (h v), baseChange_mem_perp_sup D Z FP _ _ F F' hBased p (h v) hw'⟩ (hE v).symm).2 (hL' p)
    · rintro ⟨hw, hL⟩
      have hw' := (hWiff v).2 hw
      refine ⟨hw', fun p => ?_⟩
      obtain ⟨g', hE, hMv⟩ := hm p
      exact (hMv.1 ⟨baseChange₂ D p v, baseChange_mem_perp_sup D Z FP _ _ F F' hBased p v hw⟩
        ⟨baseChange₂ D p (h v), baseChange_mem_perp_sup D Z FP _ _ F F' hBased p (h v) hw'⟩ (hE v).symm).1 (hL p)
  have himg : (h : (VS D).V → (VS D).V) '' Θs = Θs := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hΘiff x).2 hx
    · intro hv
      refine ⟨h.symm v, (hΘiff _).1 ?_, h.apply_symm_apply v⟩
      rwa [h.apply_symm_apply]
  have hU' : Submodule.map ((h : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) ΛU = ΛU := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      show h x ∈ ΛU
      rw [hfixU x hx.2]
      exact hx
    · intro x hx
      exact ⟨x, hx, hfixU x hx.2⟩
  refine ⟨hh.1, hfixU, ?_⟩
  show Submodule.map ((h : (VS D).V →ₗ[D.host.E] (VS D).V).restrictScalars (𝓞 D.host.E)) (Θ ⊔ ΛU) = Θ ⊔ ΛU
  rw [Submodule.map_sup, hU', Submodule.map_span]
  congr 2
end GlobalTheory.StabYFin
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (u u' : D.what₂.Word) (F G : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' G' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (P : Finset (PlF D)) (d0 : Dat Z FP), 4 * D.R.rS + 7 ≤ D.R.k → BaseOK (Tu D u) (Tu D u') F F' P d0 → StdOff Z P F G F' G' → TotPos (Gval F F') → ∀ (Λ : LV D) (y : Dat Z FP), Λ ∈ Formalism.L2.SG.Pf.Cnt.GlueSet (VS D).hT (Formalism.L2.SG.Pf.Cnt.UPair D G.fl G') (Formalism.L2.SG.Pf.Cnt.MMof D G.fl G') → Λ ∈ globSet G G' y → (stabY F F' y).Finite := by
  first | exact @GlobalTheory.StabYFin.stabY_finite | exact GlobalTheory.StabYFin.stabY_finite | (intros; apply GlobalTheory.StabYFin.stabY_finite <;> assumption)
