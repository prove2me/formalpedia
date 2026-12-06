-- Prove2me | solution 1 for GlobalTheory.T.exists_local_products_tendsto_frameStabiliser
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:09:34.201624+00:00
-- url     : https://prove2.me/submissions/d0c31109-869d-40d9-80b9-e06d46cd2095

import Mathlib
import Definitions.hex_36.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliser
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_5d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalProductsTendstoFrameStabiliserStatement
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_47.hex_74.Thm_GlobalTheory_IdemSupport_mt_inj
import Theorems.hex_98.hex_16.Thm_GlobalTheory_LocalApprox_cutAt_cons
import Theorems.hex_7e.hex_bd.Thm_GlobalTheory_LocalApprox_cutAt_mem_GfC
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_LocalApprox_cutAt_supp
import Theorems.hex_d1.hex_87.Thm_GlobalTheory_LocalApprox_idemE_empty
import Theorems.hex_33.hex_67.Thm_GlobalTheory_LocalApprox_indA_mem
import Theorems.hex_81.hex_ce.Thm_GlobalTheory_LocalApprox_isPlaceIdem_single
import Theorems.hex_3a.hex_ac.Thm_GlobalTheory_LocalApprox_mt_cutAt
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LocalApprox_one_fin_supp
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_LocalApprox_piece_conj
import Theorems.hex_17.hex_22.Thm_GlobalTheory_LocalApprox_placeIdem_mul_idemE
import Theorems.hex_83.hex_f2.Thm_GlobalTheory_LocalApprox_tendsto_idemE
import Theorems.hex_b6.hex_2a.Thm_GlobalTheory_LocalApprox_tendsto_mix
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem cutAt_empty (V : HSp D) (g : GA D V) : cutAt V g ∅ = 1 := by
  apply GlobalTheory.IdemSupport.mt_inj
  rw [mt_cutAt, GlobalTheory.IdemSupport.mt_one, idemE_empty, zero_smul, zero_add, sub_zero, one_smul]
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
section Indicator
variable (F : Type) [Field F] [NumberField F]
end Indicator
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem cutAt_mem_St (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) {g : GA D V} (hg : finE V g ∈ St β)
    (s : Finset (HeightOneSpectrum (𝓞 D.host.F))) : finE V (cutAt V g s) ∈ St β := by
  obtain ⟨y, hy⟩ := hg
  have hm : ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE D s) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    have h1 : ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE D s) =
        algebraMap (𝓞 D.host.E) D.host.E 1 ⊗ₜ[D.host.F] indA D.host.F s := by
      rw [map_one]
      unfold idemE
      show (Algebra.TensorProduct.comm D.host.F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.host.E)
        ((Algebra.TensorProduct.map (sndA D.host.F) (AlgHom.id D.host.F D.host.E))
          ((pairA D.host.F 0 (indA D.host.F s)) ⊗ₜ[D.host.F] (1 : D.host.E))) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul]
      rfl
    rw [h1]
    exact Formalism.UG.P.levelaf_tmul_mem (E := D.host.E) 1 (indA_mem D.host.F s)
  have hy' : β * Formalism.UG.bc (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype y * β⁻¹ =
      Formalism.UG.bc ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) g.1 := hy
  obtain ⟨y', hy''⟩ := piece_conj (Formalism.L2.Herm.intAf D.host.F D.host.E)
    ((Formalism.IndefR.Lev.swapAE D).comp (finPart D)) (idemE_mul_self s) hm β g.1 y hy'
  exact ⟨y', hy''⟩
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
section Generic
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
end Generic
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
section Generic
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
end Generic
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IdemSupport
variable {D : D7}
end GlobalTheory.IdemSupport
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem tendsto_cutAt (V : HSp D) {g : GA D V} (hg : g ∈ GfC V) : Tendsto (cutAt V g) atTop (𝓝 g) := by
  have key : ∀ h : GA D V, h ∈ GfC V →
      Tendsto (fun s => Formalism.L2.Theta.mt V (cutAt V h s)) atTop (𝓝 (Formalism.L2.Theta.mt V h)) := by
    intro h hh
    have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
    have := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
    simp only [mt_cutAt]
    exact tendsto_mix tendsto_idemE _ (one_fin_supp V hh)
  have hinv : ∀ s, (cutAt V g s)⁻¹ = cutAt V g⁻¹ s := by
    intro s
    rw [inv_eq_iff_mul_eq_one]
    apply GlobalTheory.IdemSupport.mt_inj
    rw [GlobalTheory.IdemSupport.mt_mul, mt_cutAt, mt_cutAt, GlobalTheory.IdemSupport.mix_mul (idemE_mul_self s),
      ← GlobalTheory.IdemSupport.mt_mul, mul_inv_cancel, GlobalTheory.IdemSupport.mt_one, Matrix.mul_one,
      GlobalTheory.IdemSupport.mix_self]
  have hind : Topology.IsInducing (fun h : GA D V =>
      (Formalism.L2.Theta.mt V h, MulOpposite.op (Formalism.L2.Theta.mt V h⁻¹))) :=
    Units.isEmbedding_embedProduct.isInducing.comp Topology.IsInducing.subtypeVal
  rw [hind.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds (key g hg) ?_
  refine (MulOpposite.continuous_op.tendsto _).comp ?_
  simp only [hinv]
  exact key g⁻¹ (inv_mem hg)
end GlobalTheory.LocalApprox
end
end
section
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalApprox
open GlobalTheory.IdemSupport Filter Topology
variable {D : D7}
theorem exists_local_approx : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)), ∀ g ∈ GfC V, finE V g ∈ St β → ∃ γ : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D V, Filter.Tendsto γ Filter.atTop (nhds g) ∧ ∀ s, γ s ∈ Subgroup.closure {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k} ∧ ∀ v ∈ s, ∀ ε, IsPlaceIdem D v ε → ∀ i j, algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V (γ s) i j = algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V g i j := by
  intro D V β g hg hst
  refine ⟨cutAt V g, tendsto_cutAt V hg, fun s => ⟨?_, fun v hv ε hε i j => ?_⟩⟩
  · induction s using Finset.cons_induction with
    | empty =>
      rw [cutAt_empty]
      exact Subgroup.one_mem _
    | cons v s h ih =>
      rw [cutAt_cons V g h]
      exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨cutAt_mem_GfC V g {v}, cutAt_mem_St V β hst {v}, v,
        pairA D.host.F 0 (indA D.host.F {v}), isPlaceIdem_single v, cutAt_supp V g {v}⟩) ih
  · rw [mt_cutAt]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hx := placeIdem_mul_idemE (D := D) hv hε
    linear_combination ((Formalism.L2.Theta.mt V g) i j - (1 : Matrix (Fin V.rank) (Fin V.rank) (AE D)) i j) * hx
end GlobalTheory.LocalApprox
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
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)), ∀ g ∈ GfC V, finE V g ∈ St β → ∃ γ : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D V, Filter.Tendsto γ Filter.atTop (nhds g) ∧ ∀ s, γ s ∈ Subgroup.closure {k : GA D V | k ∈ GfC V ∧ finE V k ∈ St β ∧ ∃ v ε, IsPlaceIdem D v ε ∧ SuppPl ε V k} ∧ ∀ v ∈ s, ∀ ε, IsPlaceIdem D v ε → ∀ i j, algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V (γ s) i j = algebraMap (AF D.host.F) (AE D) ε * Formalism.L2.Theta.mt V g i j := by
  first | exact @GlobalTheory.LocalApprox.exists_local_approx | exact GlobalTheory.LocalApprox.exists_local_approx | (intros; apply GlobalTheory.LocalApprox.exists_local_approx <;> assumption)
