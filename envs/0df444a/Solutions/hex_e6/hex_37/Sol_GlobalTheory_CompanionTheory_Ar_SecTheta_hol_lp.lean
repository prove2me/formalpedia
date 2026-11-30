-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.hol_lp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:06:20.604276+00:00
-- url     : https://prove2.me/submissions/1e4c206d-9b2b-426c-8dd9-afbd7c2003f5

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_15.hex_ec.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_exists_transport
import Theorems.hex_60.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_SecTheta_lp_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
variable (u : HolUnif A L g)
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (W : (A.hom ⁻¹ᵁ ⊤).toScheme.Opens) (f : Γ((A.hom ⁻¹ᵁ ⊤).toScheme, W)) :
    IsOpen {z | ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ W} ∧
      DifferentiableOn ℂ (fun z => valAt' (lp (u.ex z)) W f) {z | ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ W} := by
  obtain ⟨U, f', h⟩ := exists_transport (A.hom ⁻¹ᵁ ⊤).ι W f
  have hset : {z | ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ W} = {z | ⊤ ≤ (u.ex z).left ⁻¹ᵁ U} := by
    ext z
    have := (h (lp (u.ex z))).1
    rw [lp_comp] at this
    exact this
  obtain ⟨ho, hd⟩ := u.hol U f'
  rw [hset]
  refine ⟨ho, hd.congr fun z hz => ?_⟩
  have h2 := (h (lp (u.ex z))).2 (by rw [← Set.mem_setOf_eq (p := fun z => ⊤ ≤ (lp (u.ex z)) ⁻¹ᵁ W), hset]; exact hz)
  rw [lp_comp] at h2
  exact h2
end GlobalTheory.CompanionTheory.Ar.SecTheta
