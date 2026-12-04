-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_IrreducibleBasicOpenConnected_proof_6bb65ac4e7de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:52.899715+00:00
-- url     : https://prove2.me/submissions/ee0a9c31-8335-47f4-b4fa-64d7880dcfc3

import Mathlib
import Definitions.hex_0c.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StatementsBasicOpen
import Definitions.hex_88.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_StatementsUnbranched
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_BasicOpenSteps
import Definitions.hex_88.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLinearNoetherNormalization
import Definitions.hex_c2.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IrreducibleConnected_PIrreducibleBasicOpenConnected
import Theorems.hex_03.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IrreducibleBasicOpenConnected_fin_893e9a60a477
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace IrreducibleBasicOpenConnected
theorem _root_.solution (hU : UnbranchedPartConnected.Statement) :
    IrreducibleBasicOpenConnected.Statement := by
  intro σ _ W g hW hg
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  set φ : MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial (Fin (Fintype.card σ)) ℂ := renameEquiv ℂ e with hφ
  have hev : ∀ (y : Fin (Fintype.card σ) → ℂ) (p : MvPolynomial σ ℂ), eval y (φ p) = eval (y ∘ e) p :=
    fun y p => eval_rename (⇑e) y p
  have hcomp : ∀ x : σ → ℂ, (x ∘ e.symm) ∘ e = x := fun x => by funext i; simp
  have hW' : (W.map φ).IsPrime := Ideal.map_isPrime_of_equiv φ
  have hg' : φ g ∉ W.map φ := by
    rw [Ideal.mem_map_of_equiv]
    rintro ⟨p, hp, hpg⟩
    exact hg (φ.injective hpg ▸ hp)
  have heq : zeroLocus ℂ W \ {x : σ → ℂ | eval x g = 0} =
      (fun y : Fin (Fintype.card σ) → ℂ => y ∘ e) ''
        (ComplexSets.zeroSet (W.map φ) \ {x | eval x (φ g) = 0}) := by
    ext x
    constructor
    · rintro ⟨hxW, hxg⟩
      refine ⟨x ∘ e.symm, ⟨fun q hq => ?_, fun h => hxg ?_⟩, hcomp x⟩
      · obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_of_equiv φ q).mp hq
        rw [hev, hcomp]
        exact mem_zeroLocus_iff.mp hxW p hp
      · show eval x g = 0
        rw [← hcomp x, ← hev]
        exact h
    · rintro ⟨y, ⟨hyW, hyg⟩, rfl⟩
      refine ⟨mem_zeroLocus_iff.mpr fun p hp => ?_, fun h => hyg ?_⟩
      · show eval (y ∘ e) p = 0
        rw [← hev]
        exact hyW _ (Ideal.mem_map_of_mem φ hp)
      · show eval y (φ g) = 0
        rw [hev]
        exact h
  rw [heq]
  exact (IrreducibleBasicOpenConnected.fin hU _ (W.map φ) (φ g) hW' hg').image _
    (continuous_pi fun i => continuous_apply (e i)).continuousOn
end IrreducibleBasicOpenConnected
end GroundTheory.Heights₂.Heights.HilbertSamuel
