-- Prove2me | solution 1 for GlobalTheory.TwBridge.Lev.dc_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:15:27.415497+00:00
-- url     : https://prove2.me/submissions/ab4e5269-8a80-4f79-bbdd-a2b442d61de6

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_29.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjSymmEntry
import Definitions.hex_ca.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemStabLIff
import Definitions.hex_0a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResiduesOfCompletionAtPrimeWithUniformizer
import Definitions.hex_cb.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ToLocEqMapToMatrix
import Definitions.hex_2a.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricChainSupportOneOfPattern
import Definitions.hex_3e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRation
import Theorems.hex_96.hex_28.Thm_GlobalTheory_StepData_exists_mem_KOne
import Theorems.hex_e7.hex_94.Thm_GlobalTheory_StepData_maxM_zero
import Theorems.hex_95.hex_d1.Thm_GlobalTheory_SymSupport_mem_R_of_inR
import Theorems.hex_06.hex_ba.Thm_GlobalTheory_TwBridge_Lev_exists_approx
import Theorems.hex_56.hex_37.Thm_GlobalTheory_TwBridge_Lev_exists_phi
import Theorems.hex_44.hex_a4.Thm_GlobalTheory_TwBridge_Lev_inR_of_mem_R
import Theorems.hex_a8.hex_1a.Thm_GlobalTheory_TwBridge_Lev_mem_rationalFirstParabolic_iff_localGL_mem_rootExchange
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge
open GlobalTheory.SymBridge (toLoc IsOrd yPos xPos IsCompl)
open GlobalTheory.SymSupport (InR mem_R_of_inR)
noncomputable section
open GlobalTheory GlobalTheory.TwBridge GlobalTheory.TwBridge.Lev
variable {E k : Type} [Field E] [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ι : E →+* k)
  {B : Type} [Fintype B] [DecidableEq B]
theorem solution (hι : DenseRange ι) {A : Type} [Fintype A] [DecidableEq A] {n c : ℕ} {pos : A → ℕ} (hpos : ∀ a, pos a < n)
    {e : A ⊕ Fin c ≃ Fin (n + c)} (he : IsOrd (yPos pos n) e) (J : Subgroup (GL (A ⊕ Fin c) k)) (hJ : KOne k _ ≤ J)
    (J₀ : Subgroup ((Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E))) (hJ₀ : ∀ γ, phi ι e γ ∈ J ↔ γ ∈ J₀)
    (γ γ' : (Fin (n + c) → E) ≃ₗ[E] (Fin (n + c) → E)) :
    (∃ r ∈ Loc.R1 E n c, ∃ κ ∈ J₀, γ' = r * γ * κ) ↔ DoubleCoset.mk (GlobalTheory.RootEx.R k A c 1) J (phi ι e γ) =
      DoubleCoset.mk (GlobalTheory.RootEx.R k A c 1) J (phi ι e γ') := by
  rw [DoubleCoset.eq]
  constructor
  · rintro ⟨r, hr, κ, hκ, rfl⟩
    exact ⟨_, (mem_rationalFirstParabolic_iff_localGL_mem_rootExchange ι hpos he r).1 hr, _, (hJ₀ κ).2 hκ, by rw [map_mul, map_mul]⟩
  · rintro ⟨r, hr, κ, hκ, h⟩
    set g := phi ι e γ with hg
    have hU : IsOpen {M : Matrix (A ⊕ Fin c) (A ⊕ Fin c) k | MaxM ((g⁻¹).val * M * (r * g).val - 1)} := by
      simp only [MaxM, Set.setOf_forall]
      refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
      exact IsOpen.preimage (f := fun M : Matrix (A ⊕ Fin c) (A ⊕ Fin c) k => ((g⁻¹).val * M * (r * g).val - 1) i j)
        (t := {z | valuation k z < 1}) (by fun_prop) (by simpa using (valuation k).isOpen_ball 1)
    obtain ⟨M₀, h1, h2⟩ := exists_approx ι hι (r⁻¹).val hU (by
      change MaxM _
      rw [← Units.val_mul, ← Units.val_mul, show g⁻¹ * r⁻¹ * (r * g) = 1 by group, Units.val_one, sub_self]
      exact maxM_zero)
    obtain ⟨u, hu, eu⟩ := exists_mem_KOne h1
    have ev : (g * u * (r * g)⁻¹).val = M₀.map ι := by
      rw [Units.val_mul, Units.val_mul, eu, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul,
        Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    obtain ⟨ρ, hρ⟩ := exists_phi ι e M₀ _ ev
    have hi := inR_of_mem_R (inv_mem hr)
    have hρR : ρ ∈ Loc.R1 E n c := by
      rw [mem_rationalFirstParabolic_iff_localGL_mem_rootExchange ι hpos he, hρ]
      refine mem_R_of_inR ?_
      rw [ev]
      exact ⟨fun l s => by rw [h2 _ _ (by rw [hi.1]; simp)]; simp, fun a i hl => h2 _ _ (hi.2 a i hl)⟩
    refine ⟨ρ⁻¹, inv_mem hρR, γ⁻¹ * ρ * γ', (hJ₀ _).1 ?_, by group⟩
    rw [map_mul, map_mul, map_inv, hρ, h, ← hg, show g⁻¹ * (g * u * (r * g)⁻¹) * (r * g * κ) = u * κ by group]
    exact mul_mem (hJ hu) hκ
