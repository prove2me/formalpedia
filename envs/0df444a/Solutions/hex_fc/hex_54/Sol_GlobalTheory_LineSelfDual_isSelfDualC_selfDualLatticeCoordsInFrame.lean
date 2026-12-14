-- Prove2me | solution 1 for GlobalTheory.LineSelfDual.isSelfDualC_selfDualLatticeCoordsInFrame
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:16:50.815308+00:00
-- url     : https://prove2.me/submissions/a9242eca-cfa2-4ad2-8cfb-9153c7732f9e

import Definitions.hex_5b.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SymRead
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_0b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameCoordsMemSelfDualLatticeCoordsIff
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.RootEx GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.SplitWeil GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LineSelfDual

theorem solution (D : D7) (S : HSp D) : IsSelfDualC S (selfDualLatticeCoordsInHermitianFrame D S) := by
  have key : ∀ u v : S.V, ∑ i, ∑ j, star (S.frame.equivFun u i) * S.gram i j * S.frame.equivFun v j
      = S.hT u v := by
    intro u v
    conv_rhs => rw [← S.frame.sum_repr u, ← S.frame.sum_repr v]
    simp only [map_sum, LinearMap.map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, Module.Basis.equivFun_apply, HSpace.gram, Finset.mul_sum, starRingEnd_apply,
      RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have memΛ : ∀ y, y ∈ selfDualLatticeCoordsInHermitianFrame D S ↔
      S.frame.equivFun.symm y ∈ S.L0 := by
    intro y
    unfold selfDualLatticeCoordsInHermitianFrame
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have e : S.frame.equivFun.symm
          ((S.frame.equivFun.restrictScalars (𝓞 D.host.E)).toLinearMap v) = v :=
        S.frame.equivFun.symm_apply_apply v
      rw [e]
      exact hv
    · intro h
      exact ⟨_, h, S.frame.equivFun.apply_symm_apply y⟩
  have hU := S.baseLattice_isUnimodular
  unfold Formalism.HermitianLatticesTheory.IsUnimodular Formalism.HermitianLatticesTheory.dual
    Formalism.E.hdual at hU
  have memL0 : ∀ z : S.V, z ∈ S.L0 ↔
      ∀ w ∈ S.L0, ∃ b : 𝓞 D.host.E, (b : D.host.E) = S.hT w z := by
    intro z
    conv_lhs => rw [← hU]
    simp only [Submodule.mem_iInf, Submodule.mem_comap, LinearMap.restrictScalars_apply,
      Submodule.mem_one]
  refine ⟨?_, ?_⟩
  · refine ⟨S.standardTuple_isLattice.fg.map _, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hy : S.frame.equivFun.symm y ∈ Submodule.span D.host.E (S.L0 : Set S.V) := by
      rw [S.standardTuple_isLattice.span_eq_top]; trivial
    have h2 := Submodule.apply_mem_span_image_of_mem_span
      (S.frame.equivFun : S.V →ₗ[D.host.E] (Fin S.rank → D.host.E)) hy
    rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h2
    have e : ((selfDualLatticeCoordsInHermitianFrame D S : Submodule _ _) :
        Set (Fin S.rank → D.host.E)) = S.frame.equivFun '' (S.L0 : Set S.V) := by
      unfold selfDualLatticeCoordsInHermitianFrame
      rw [Submodule.map_coe]
      rfl
    rw [e]
    exact h2
  · intro y
    rw [memΛ y, memL0]
    constructor
    · intro h x hx
      rw [memΛ x] at hx
      obtain ⟨b, hb⟩ := h _ hx
      refine ⟨b, ?_⟩
      rw [hb, ← key]
      simp only [LinearEquiv.apply_symm_apply]
    · intro h w hw
      have hx : S.frame.equivFun w ∈ selfDualLatticeCoordsInHermitianFrame D S := by
        rw [memΛ, LinearEquiv.symm_apply_apply]
        exact hw
      obtain ⟨b, hb⟩ := h _ hx
      refine ⟨b, ?_⟩
      rw [hb, ← key, LinearEquiv.apply_symm_apply]
