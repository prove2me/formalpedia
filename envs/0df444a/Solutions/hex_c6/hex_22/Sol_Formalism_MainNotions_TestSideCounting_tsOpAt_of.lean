-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.tsOpAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:27:52.55769+00:00
-- url     : https://prove2.me/submissions/1b705d5a-8837-4a44-8528-8f6961e57582

import Definitions.hex_e8.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfThree
import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_d9.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_BaseMatrixAlgebra
import Theorems.hex_b6.hex_58.Thm_Formalism_MainNotions_Pf14_flW_dom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model.TS (fockR)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq]
    [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (hS : HidaSetting p n' W Qq O Kf ι σ j w) (hX : RestTSX)
    {m : ℕ} (r : ℕ) (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest lam : Fin n' → Fin (m + 1) → ℤ)
    (hlam : IsDominant lam) (c0 : ℕ)
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hOp : OpFAt TT d rest c0 Θ) : TSOpAt p n' (W := W) ι σ w r TT d rest lam c0 Θ := by
  obtain ⟨Ψ0, a0, ha0, t0, f0⟩ := hX p n' W Qq O Kf ι σ j w hS m r lam hlam
  obtain ⟨Ψf, af, haf, tf, ff⟩ := hX p n' W Qq O Kf ι σ j w hS m r (flW d) (flW_dom d)
  refine ⟨Ψ0, Ψf, t0, tf, ?_⟩
  intro β F s u hu
  obtain ⟨F', h1, h2⟩ := hOp ((p : Kf) ^ Ar r rest * ((p : Kf) ^ kap1 p lam * a0) / af) β s F
  refine ⟨F', h1, ?_⟩
  intro T z hz
  have e1 : T (Θ F') = af * fockR ((Θ F' : Vsp Kf (flW (m := m) d)) :
      MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) (Ψf T : Vsp Kf (flW (m := m) d)) := by
    rw [← ff (Ψf T) (Θ F'), LinearEquiv.symm_apply_apply]
  rw [e1, h2 (Ψf T), f0 z u, hu, hz]
  field_simp
end Formalism.MainNotions.TestSideCounting
