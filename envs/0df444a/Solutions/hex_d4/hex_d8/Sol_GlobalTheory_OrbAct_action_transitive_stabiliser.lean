-- Prove2me | solution 1 for GlobalTheory.OrbAct.action_transitive_stabiliser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:40:28.051581+00:00
-- url     : https://prove2.me/submissions/f6e84da2-1c6b-4b04-a1ee-d48f280a5a54

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_90.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFramesSameGramOneUnitaryOrbitStatement
import Definitions.hex_49.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnitaryOrbitActionTransitiveWithStabilizer
import Theorems.hex_6c.hex_2c.Thm_GlobalTheory_OrbAct_smul_def
import Theorems.hex_6d.hex_3b.Thm_GlobalTheory_OrbAct_base_val
import Theorems.hex_3f.hex_a3.Thm_GlobalTheory_OrbAct_transitive
import Theorems.hex_8e.hex_66.Thm_GlobalTheory_OrbAct_stab_left
import Theorems.hex_8c.hex_85.Thm_GlobalTheory_OrbAct_stab_right
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.OrbAct
variable {D : D7}
attribute [local semireducible] act

namespace GlobalTheory.OrbAct
theorem _root_.solution : ∀ (D : D7) (V V₀ W : HSp D) (ρ : ℕ) (d : HypDec V V₀ ρ)
    (x₀ : Matrix (Fin W.rank) (Fin ρ) D.host.E) (hx : IsBase W x₀),
    ∃ (_ : MulAction ((NFlagQ V d.e).prod (GQ W)) (Orb W x₀)) (y₀ : Orb W x₀), y₀.1 = x₀ ∧
      (∀ (γ : (NFlagQ V d.e).prod (GQ W)) (x : Orb W x₀),
        (rat (γ • x).1 : Mx D W.rank ρ) ⬝ blockX d γ.1.1.1 = mt W γ.1.2 ⬝ rat x.1) ∧
      (∀ x : Orb W x₀, ∃ γ : (NFlagQ V d.e).prod (GQ W), γ • y₀ = x) ∧
      ((MulAction.stabilizer ((NFlagQ V d.e).prod (GQ W)) y₀).map (Subgroup.subtype _)).comap (MonoidHom.inl _ _) =
        (GQ V ⊓ radX d).subgroupOf (flagN d) ∧
      ((MulAction.stabilizer ((NFlagQ V d.e).prod (GQ W)) y₀).map (Subgroup.subtype _)).map (MonoidHom.snd _ _) =
        GQ W ⊓ Rgrp W (rat x₀) := by
  intro D V V₀ W ρ d x₀ hx
  refine ⟨mulAct d hx, base hx, base_val hx, ?_, ?_, ?_, ?_⟩
  · intro γ x
    rw [smul_def]
    exact act_spec d hx γ x
  · intro x
    obtain ⟨γ, hγ⟩ := transitive d hx x
    exact ⟨γ, by rw [smul_def]; exact hγ⟩
  · ext n
    rw [Subgroup.mem_comap, Subgroup.mem_map, Subgroup.mem_subgroupOf, ← stab_left d hx n]
    constructor
    · rintro ⟨γ, hγ, e⟩
      exact ⟨γ, (hγ : act d hx γ (base hx) = base hx), e⟩
    · rintro ⟨γ, hγ, e⟩
      exact ⟨γ, (hγ : act d hx γ (base hx) = base hx), e⟩
  · ext h
    rw [← stab_right d hx h]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hp
      exact ⟨γ, (hγ : act d hx γ (base hx) = base hx), rfl⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact Subgroup.mem_map.2 ⟨γ.1, Subgroup.mem_map.2 ⟨γ, (hγ : act d hx γ (base hx) = base hx), rfl⟩, rfl⟩
end GlobalTheory.OrbAct
