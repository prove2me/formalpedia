-- Prove2me | solution 1 for GlobalTheory.T.exists_idempotentPlaceChart_finiteAdeles
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:32:20.647703+00:00
-- url     : https://prove2.me/submissions/961c6cf7-fb42-405e-abc4-55036ce4ee4e

import Mathlib
import Definitions.hex_20.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdeles
import Definitions.hex_41.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasShape
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentPlaceChartFiniteAdelesStatement
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_d7.hex_5d.Thm_Formalism_UG_P_global_lattice_one_holds
import Theorems.hex_25.hex_5a.Thm_Formalism_UG_P_integral_adele_approximation_holds
import Theorems.hex_99.hex_ab.Thm_GlobalTheory_AdjDatumNe_toEAf_surjective
import Theorems.hex_98.hex_61.Thm_GlobalTheory_DownLift_SplitCoef_residue_eq_zero_iff_val_lt
import Theorems.hex_73.hex_91.Thm_GlobalTheory_DownLift_SplitCoef_toEAf_idem_mul_eq_zero
import Theorems.hex_89.hex_72.Thm_GlobalTheory_IdemModTwo_SplitAt_exists_scalar
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_e8.hex_9c.Thm_GlobalTheory_IdemModTwo_inF_finPart
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_IdemModTwo_inF_mem
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_4d.hex_86.Thm_GlobalTheory_SplitChart_comp_algebraMap
import Theorems.hex_dd.hex_f8.Thm_GlobalTheory_SplitChart_comp_apply
import Theorems.hex_34.hex_c5.Thm_GlobalTheory_SplitChart_comp_fj
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_SplitChart_comp_mem
import Theorems.hex_d2.hex_d9.Thm_GlobalTheory_SplitChart_comp_self
import Theorems.hex_1a.hex_a8.Thm_GlobalTheory_SplitChart_finPart_mem
import Theorems.hex_39.hex_33.Thm_GlobalTheory_SplitFrame_exists_factor
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_SplitIdem_singleV_mem_intAf
import Theorems.hex_70.hex_38.Thm_GlobalTheory_ThetaSupport_val_lt_one_of_mem
import Theorems.hex_0b.hex_87.Thm_P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem fj_mul_tmul (β α : Af D.host.F) (x : D.host.E) :
    fj D β * pairA D.host.F 0 α ⊗ₜ[D.host.F] x = pairA D.host.F 0 (β * α) ⊗ₜ[D.host.F] x := by
  show (_ ⊗ₜ _) * _ = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  congr 1
  exact Prod.ext (mul_zero _) rfl
end GlobalTheory.IdemModTwo
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
theorem fj_mul_mem {β : Af D.host.F} (hβ : β ∈ intAf D.host.F) {z : Formalism.L2.Theta.AE D} (hz : z ∈ intL D) :
    fj D β * z ∈ intL D := by
  induction hz using AddSubgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, o, rfl⟩ := hw
    refine AddSubgroup.subset_closure ⟨β * α, fun v => ?_, o, fj_mul_tmul β α _⟩
    rw [map_mul]
    exact mul_mem (hβ v) (hα v)
  | zero => rw [mul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | neg x _ hx => rw [mul_neg]; exact neg_mem hx
end GlobalTheory.IdemModTwo
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitChart
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
end GlobalTheory.SplitChart
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.LatVac
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.SplitIdem
section Local
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
end Local
end GlobalTheory.SplitIdem
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitChart
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
theorem chart_comp (he : SplitAt D v e) : Chart e v (comp he) := by
  refine ⟨fun a => ⟨fj D (singleV D.host.F v a), by rw [comp_fj, evalV_singleV_same]⟩, fun a => ⟨fun h => ?_, fun h => ?_⟩,
    comp_algebraMap he, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : singleV D.host.F v 0 = 0 := by
      rw [← sub_self (0 : Fv D.host.F v), singleV_sub, sub_self]
    rw [sc_spec he, ← comp_apply, h, h0, map_zero, zero_mul]
  · rw [← one_mul (comp he a), ← comp_self he, ← map_mul, h, map_zero]
  · have h1 := comp_mem he (inF_mem h)
    rw [inF_finPart, ← mul_assoc, he.one_mul', map_mul, comp_self, one_mul] at h1
    exact isInt_Ov.2 h1
  · rw [sc_spec he]
    exact finPart_mem (fj_mul_mem (singleV_mem_intAf D.host.F v ⟨_, isInt_Ov.1 h⟩) he.mem)
end GlobalTheory.SplitChart
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix GlobalTheory.SplitHecke
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitChart
open GlobalTheory.IdemModTwo GlobalTheory.SplitIdem
variable {D : D7} {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
theorem exists_chart : ∀ {D : D7} (e : AE D), IsSplitIdem D e →
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (π : AE D →+* Fv D.host.F v), Chart e v π := by
  intro D e h
  obtain ⟨v, he⟩ := (isSplitIdem_iff e).1 h
  exact ⟨v, comp he, chart_comp he⟩
end GlobalTheory.SplitChart
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
end Res
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
end Res
end Formalism.L2.DIV
end
end
section
noncomputable section
namespace Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
section Res
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {E}
variable {F}
end Res
end Formalism.L2.DIV
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DefLift
namespace GlobalTheory.ThetaSupport
open GlobalTheory.IdemModTwo GlobalTheory.SplitHecke
variable {D : D7}
variable {v : HeightOneSpectrum (𝓞 D.host.F)} {e : AE D}
variable {π : AE D →+* Fv D.host.F v} {PP : Pl D.host.E}
theorem exists_chart_levels (he : Formalism.L2.NTheta.IsIdemAt e PP) (hπ : Chart e v π) :
    ∃ φ : Datum.EAf D →+* Fv D.host.F v, (∀ z, φ (toEAf D z) = π z) ∧
      ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, resS D.host.F PP s = 0 → Valued.v (φ s) < 1 := by
  obtain ⟨φ₀, h₀⟩ := GlobalTheory.SplitFrame.exists_factor hπ
  let φ : Datum.EAf D →+* Fv D.host.F v := φ₀.comp
    (Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E).symm.toAlgHom.toRingHom
  have hφ : ∀ z, φ (toEAf D z) = π z := fun z => by
    rw [← h₀]
    exact congrArg φ₀ ((Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E).symm_apply_apply _)
  obtain ⟨hi, -⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D e PP he
  have hint : ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, Valued.v (φ s) ≤ 1 := fun s => by
    obtain ⟨a, ha⟩ := GlobalTheory.AdjDatumNe.toEAf_surjective (D := D) s
    rw [← ha, hφ]
    refine isInt_Ov.1 ((hπ.2.2.2 a).1 (GlobalTheory.PlaceDatum.finPart_mem_of_toEAf ?_))
    rw [RingHom.map_mul, ha]
    exact mul_mem hi s.2
  refine ⟨φ, hφ, fun s h => ?_⟩
  have hm : s ∈ idS D.host.F PP.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact (map_eq_zero_iff _ (RingEquiv.ofBijective (cmpS D.host.F PP.asIdeal)
      (cmpS_bij (F := D.host.F) PP.asIdeal PP.ne_bot)).symm.injective).1 h
  clear h
  refine Submodule.span_induction (p := fun s _ => Valued.v (φ (s : Formalism.L2.Herm.intAf D.host.F D.host.E)) < 1)
    ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨x, hx, rfl⟩
    have : φ (oToS D.host.F D.host.E x : Formalism.L2.Herm.intAf D.host.F D.host.E) = π (incA D (x : D.host.E)) :=
      hφ (incA D (x : D.host.E))
    rw [this]
    exact val_lt_one_of_mem he hπ hx
  · simp
  · intro x y _ _ hx hy
    rw [Subring.coe_add, RingHom.map_add]
    exact Valuation.map_add_lt _ hx hy
  · intro c x _ hx
    rw [smul_eq_mul, Subring.coe_mul, RingHom.map_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hint c)).trans_lt hx
end GlobalTheory.ThetaSupport
end
end
section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
namespace GlobalTheory.DownLift.SplitCoef
variable {D : D7}
set_option maxHeartbeats 1000000
theorem exists_levChart : ∀ (D : D7) (e : AE D) (PP : Pl D.host.E), Formalism.L2.NTheta.IsIdemAt e PP →
    ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (φ : Formalism.IndefR.Lev.EAf D →+* Fv D.host.F v)
      (ι : kP PP ≃+* IsLocalRing.ResidueField (GlobalTheory.SplitHecke.Ov D v)), LevChart e PP v φ ι := by
  intro D e PP he
  obtain ⟨v, π, hπ⟩ := GlobalTheory.SplitChart.exists_chart e he.1
  obtain ⟨φ, hφ, hres⟩ := GlobalTheory.ThetaSupport.exists_chart_levels he hπ
  obtain ⟨hi, hi1⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D e PP he
  have hπe : π e = 1 := by
    have h0 : π (1 - e) = 0 := (hπ.2.1 _).2 (by rw [mul_sub, mul_one, he.1.1, sub_self])
    rw [map_sub, map_one, sub_eq_zero] at h0
    exact h0.symm
  have hint_iff : ∀ a : AE D, toEAf D (e * a) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E ↔
      π a ∈ v.adicCompletionIntegers D.host.F := by
    intro a
    rw [← GlobalTheory.SplitHecke.isInt_Ov, ← hπ.2.2.2 a]
    exact ⟨GlobalTheory.PlaceDatum.finPart_mem_of_toEAf, GlobalTheory.IdemRes.toEAf_mem_of_finPart⟩
  have hsurj : Function.Surjective φ := fun y => by
    obtain ⟨a, ha⟩ := hπ.1 y
    exact ⟨toEAf D a, by rw [hφ, ha]⟩
  have hint : ∀ s : Formalism.L2.Herm.intAf D.host.F D.host.E, φ s ∈ v.adicCompletionIntegers D.host.F := by
    intro s
    obtain ⟨a, ha⟩ := GlobalTheory.AdjDatumNe.toEAf_surjective (D := D) (s : Formalism.IndefR.Datum.EAf D)
    rw [← ha, hφ, ← hint_iff, map_mul, ha]
    exact mul_mem hi s.2
  let g : Formalism.L2.Herm.intAf D.host.F D.host.E →+* IsLocalRing.ResidueField (GlobalTheory.SplitHecke.Ov D v) :=
    (IsLocalRing.residue (GlobalTheory.SplitHecke.Ov D v)).comp
      ((φ.comp (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype).codRestrict (v.adicCompletionIntegers D.host.F) hint)
  have hg : ∀ s, g s = IsLocalRing.residue (GlobalTheory.SplitHecke.Ov D v) ⟨φ s, hint s⟩ := fun s => rfl
  have hrsurj : Function.Surjective (resS D.host.F PP) := fun q => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨_, resS_oToS PP x⟩
  have hker : RingHom.ker (resS D.host.F PP) ≤ RingHom.ker g := fun s hs => by
    rw [RingHom.mem_ker] at hs ⊢
    rw [hg, residue_eq_zero_iff_val_lt]
    exact hres s hs
  let ι₀ : kP PP →+* IsLocalRing.ResidueField (GlobalTheory.SplitHecke.Ov D v) :=
    RingHom.liftOfRightInverse (resS D.host.F PP) (Function.surjInv hrsurj) (Function.rightInverse_surjInv hrsurj) ⟨g, hker⟩
  have hι₀ : ∀ s, ι₀ (resS D.host.F PP s) = g s := fun s =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ s
  haveI := PP.isMaximal
  letI : Field (kP PP) := Ideal.Quotient.field PP.asIdeal
  have hbij : Function.Bijective ι₀ := by
    refine ⟨RingHom.injective ι₀, fun r => ?_⟩
    obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective r
    obtain ⟨z, hz⟩ := hsurj (o : Fv D.host.F v)
    obtain ⟨a, rfl⟩ := GlobalTheory.AdjDatumNe.toEAf_surjective (D := D) z
    have hm : toEAf D e * toEAf D a ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
      rw [← map_mul, hint_iff, ← hφ, hz]
      exact o.2
    refine ⟨resS D.host.F PP ⟨_, hm⟩, ?_⟩
    rw [hι₀, hg]
    congr 1
    apply Subtype.ext
    show φ (toEAf D e * toEAf D a) = (o : Fv D.host.F v)
    rw [map_mul, hz, hφ e, hπe, one_mul]
  refine ⟨v, φ, RingEquiv.ofBijective ι₀ hbij, hsurj, fun z => ?_, fun z => ?_, fun s o ho => ?_⟩
  · obtain ⟨a, rfl⟩ := GlobalTheory.AdjDatumNe.toEAf_surjective (D := D) z
    rw [hφ, hπ.2.1, ← map_mul, toEAf_idem_mul_eq_zero he.1]
  · obtain ⟨a, rfl⟩ := GlobalTheory.AdjDatumNe.toEAf_surjective (D := D) z
    rw [← map_mul, hint_iff, hφ]
  · change ι₀ (resS D.host.F PP s) = _
    rw [hι₀, hg]
    congr 1
    exact Subtype.ext ho.symm
end GlobalTheory.DownLift.SplitCoef
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.DownLift.SplitCoef
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (e : AE D) (PP : Pl D.host.E), Formalism.L2.NTheta.IsIdemAt e PP → ∃ (v : HeightOneSpectrum (𝓞 D.host.F)) (φ : Formalism.IndefR.Lev.EAf D →+* Fv D.host.F v) (ι : kP PP ≃+* IsLocalRing.ResidueField (GlobalTheory.SplitHecke.Ov D v)), LevChart e PP v φ ι := by
  first | exact @GlobalTheory.DownLift.SplitCoef.exists_levChart | exact GlobalTheory.DownLift.SplitCoef.exists_levChart | (intros; apply GlobalTheory.DownLift.SplitCoef.exists_levChart <;> assumption)
