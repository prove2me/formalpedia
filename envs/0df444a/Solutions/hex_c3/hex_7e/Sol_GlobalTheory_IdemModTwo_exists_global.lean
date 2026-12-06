-- Prove2me | solution 1 for GlobalTheory.IdemModTwo.exists_global
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:23:27.719325+00:00
-- url     : https://prove2.me/submissions/25eebba3-9e04-4186-ad95-93f634dece1e

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_2e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIntegralSplitIdempotentOverTwo
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneEqSumPlaceIdempotentsOverTwoAddTwoMul
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_09.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSplitIdempotentsOfRelTraceOneModTwo
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_98.hex_6b.Thm_GlobalTheory_IdemModTwo_SplitAt_decomp
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_a0.hex_00.Thm_GlobalTheory_IdemModTwo_SplitAt_orth
import Theorems.hex_ed.hex_fb.Thm_GlobalTheory_IdemModTwo_SplitAt_pl_mul
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_16.hex_d9.Thm_GlobalTheory_IdemModTwo_fj_inj
import Theorems.hex_41.hex_f2.Thm_GlobalTheory_IdemModTwo_fj_mul_mem
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_IdemModTwo_pl_mul_pl
import Theorems.hex_da.hex_fa.Thm_GlobalTheory_IdemModTwo_singleV_mul
import Theorems.hex_62.hex_f9.Thm_GlobalTheory_IdemModTwo_singleV_sub
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_IdemModTwo_val_two_lt
import Theorems.hex_23.hex_fd.Thm_GlobalTheory_LatVac_one_eq_sum_singleV_add_two_mul
import Theorems.hex_48.hex_e1.Thm_GlobalTheory_SplitIdem_exists_split_idempotent
import Theorems.hex_9c.hex_18.Thm_GlobalTheory_SplitIdem_singleV_mem_intAf
import Theorems.hex_0b.hex_87.Thm_P2M_GlobalTheory_IdemModTwo_SplitAt_one_mul__38c5e94293ed
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 800000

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
theorem exists_local (W : Formalism.L2.Theta.AE D) (h1 : W + cA D W = fj D 1) (t : D.host.F) (ht : IsIntegral ℤ t)
    (h2 : W * cA D W = fj D (algebraMap D.host.F (Af D.host.F) (2 * t)))
    (v : HeightOneSpectrum (𝓞 D.host.F)) (hv : (2 : 𝓞 D.host.F) ∈ v.asIdeal) :
    ∃ e, SplitAt D v e ∧ ∃ a ∈ intL D, pl D v * W - e = 2 * a := by
  obtain ⟨e, he1, he2, he3, -⟩ := exists_split_idempotent D v hv
  have he : SplitAt D v e := ⟨he1, he2, he3⟩
  obtain ⟨a, ha, h⟩ := he.decomp W (by rw [h1, ← map_mul, mul_one]) _ (by rw [h2, mul_comm])
  obtain ⟨⟨g, hg⟩, hga⟩ := val_two_lt D.host.F v hv t ht a ha
  have hgi : singleV D.host.F v g ∈ intAf D.host.F := singleV_mem_intAf D.host.F v ⟨g, hg⟩
  have h2g : fj D (singleV D.host.F v (2 * g)) = 2 * fj D (singleV D.host.F v g) := by
    rw [← map_ofNat (evalV D.host.F v) 2, ← singleV_mul, two_mul, two_mul, map_add]
  have h1g : fj D (singleV D.host.F v (1 - 2 * g)) = pl D v - 2 * fj D (singleV D.host.F v g) := by
    rw [singleV_sub, map_sub, h2g]
  rcases hga with rfl | hga
  · refine ⟨cA D e, he.conj, _, fj_mul_mem hgi (sub_mem he.mem he.conj.mem), ?_⟩
    linear_combination h + e * h2g + cA D e * h1g + he.conj.pl_mul
  · obtain rfl : a = 1 - 2 * g := by rw [← hga]; ring
    refine ⟨e, he, _, fj_mul_mem hgi (sub_mem he.conj.mem he.mem), ?_⟩
    rw [sub_sub_cancel] at h
    linear_combination h + cA D e * h2g + e * h1g + he.pl_mul
end GlobalTheory.IdemModTwo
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

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdemModTwo
open GlobalTheory.SplitIdem
variable (D : D7)
variable {D}
set_option maxHeartbeats 800000
theorem solution (W : Formalism.L2.Theta.AE D) (hW : W ∈ intL D) (h3 : fj D 1 * W = W) (h1 : W + cA D W = fj D 1)
    (t : D.host.F) (ht : IsIntegral ℤ t) (h2 : W * cA D W = fj D (algebraMap D.host.F (Af D.host.F) (2 * t))) :
    ∃ s : Finset (Formalism.L2.Theta.AE D),
      (∀ e ∈ s, IsSplitIdem D e ∧ ∀ e' ∈ s, e ≠ e' → e * e' = 0 ∧ e * cA D e' = 0) ∧
      (∃ a ∈ intL D, W - ∑ e ∈ s, e = 2 * a) ∧ (∃ a ∈ intL D, fj D 1 - ∑ e ∈ s, (e + cA D e) = 2 * a) ∧
      ∀ e, IsSplitIdem D e → e ∈ intL D ∧ (e ∈ s ∨ cA D e ∈ s ∨ ∃ a ∈ intL D, e = 2 * a) := by
  obtain ⟨P, hP, -, β, hβ, hone⟩ := GlobalTheory.LatVac.one_eq_sum_singleV_add_two_mul D.host.F
  have hloc : ∀ v, ∃ e : Formalism.L2.Theta.AE D, ∃ a : Formalism.L2.Theta.AE D, v ∈ P → SplitAt D v e ∧ a ∈ intL D ∧
      pl D v * W - e = 2 * a := fun v => by
    by_cases hv : v ∈ P
    · obtain ⟨e, he, a, ha, h⟩ := exists_local W h1 t ht h2 v (hP v hv)
      exact ⟨e, a, fun _ => ⟨he, ha, h⟩⟩
    · exact ⟨0, 0, fun h => absurd h hv⟩
  choose f g hfg using hloc
  have hinj : ∀ v ∈ P, ∀ v' ∈ P, f v = f v' → v = v' := fun v hv v' hv' h => by
    by_contra hne
    have h3 : pl D v = pl D v' := by rw [← (hfg v hv).1.2.2, ← (hfg v' hv').1.2.2, h]
    have h4 := congrArg (evalV D.host.F v) (fj_inj D h3)
    rw [evalV_singleV_same, evalV_singleV_ne _ v' _ hne] at h4
    exact one_ne_zero h4
  have hone' : fj D 1 = ∑ v ∈ P, pl D v + 2 * fj D β := by
    rw [hone, map_add, map_sum, two_mul, two_mul, map_add]
  have h1L : fj D 1 ∈ intL D :=
    AddSubgroup.subset_closure ⟨1, fun v => by rw [map_one]; exact one_mem _, 1, rfl⟩
  refine ⟨P.image f, fun e he => ?_, ⟨∑ v ∈ P, g v + fj D β * W,
    add_mem (sum_mem fun v hv => (hfg v hv).2.1) (fj_mul_mem hβ hW), ?_⟩,
    ⟨fj D β * fj D 1, fj_mul_mem hβ h1L, ?_⟩, fun e he => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 he
    refine ⟨(isSplitIdem_iff _).2 ⟨v, (hfg v hv).1⟩, fun e' he' hne => ?_⟩
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 he'
    have hvv : v ≠ v' := fun h => hne (by rw [h])
    exact ⟨(hfg v hv).1.orth (hfg v' hv').1 hvv, (hfg v hv).1.orth (hfg v' hv').1.conj hvv⟩
  · have h4 : ∑ v ∈ P, (pl D v * W - f v) = ∑ v ∈ P, 2 * g v :=
      Finset.sum_congr rfl fun v hv => (hfg v hv).2.2
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
    rw [Finset.sum_image hinj]
    linear_combination h4 - h3 + W * hone'
  · rw [Finset.sum_image hinj, Finset.sum_congr rfl fun v hv => (hfg v hv).1.2.2, ← map_mul, mul_one]
    exact sub_eq_of_eq_add' hone'
  · obtain ⟨v, hv⟩ := (isSplitIdem_iff _).1 he
    refine ⟨hv.mem, ?_⟩
    by_cases hvP : v ∈ P
    · rcases (hfg v hvP).1.unique hv with h | h
      · exact Or.inl (Finset.mem_image.2 ⟨v, hvP, h.symm⟩)
      · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨v, hvP, h.symm⟩))
    · refine Or.inr (Or.inr ⟨fj D β * e, fj_mul_mem hβ hv.mem, ?_⟩)
      have h5 : ∑ v' ∈ P, pl D v' * e = 0 := Finset.sum_eq_zero fun v' hv' => by
        have hne : v' ≠ v := fun h => hvP (by rw [← h]; exact hv')
        linear_combination e * pl_mul_pl (D := D) hne - pl D v' * hv.pl_mul
      rw [← Finset.sum_mul] at h5
      linear_combination h5 - hv.one_mul' + e * hone'
