-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.LeadingMinorIntegrality.hT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:35:39.685374+00:00
-- url     : https://prove2.me/submissions/69fffc9e-6d23-4893-8b3c-4c5f7b030bfe

import Mathlib
import Definitions.hex_13.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BlockEndMinorsOfCell
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_02.hex_13.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscriminantRealSubfield
import Definitions.hex_b3.hex_72.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeadingMinorIntegrality
import Theorems.hex_87.hex_3e.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_dI_ne_bot
import Theorems.hex_9d.hex_74.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_star_mem_inv
import Theorems.hex_ff.hex_f6.Thm_Formalism_MainNotions_LatticeGluingRadicals_d_Lam_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.LeadingMinorIntegrality
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E
namespace Formalism.L2.SG.NGCut.LeadingMinorIntegrality
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hun : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) (m n : ℕ)
    (v v' : (VS D).V) (hv : ∀ x ∈ (((dI D ^ m : Ideal (𝓞 D.host.E)) : FI))⁻¹, x • v ∈ Λ)
    (hv' : ∀ y ∈ (((dI D ^ n : Ideal (𝓞 D.host.E)) : FI))⁻¹, y • v' ∈ Λ) :
    ∃ o ∈ dI D ^ (m + n), (o : D.host.E) = (VS D).hT v v' := by
  set Z := (VS D).hT v v' with hZ
  set A : FI := (((dI D ^ m : Ideal (𝓞 D.host.E)) : FI))⁻¹
  set B : FI := (((dI D ^ n : Ideal (𝓞 D.host.E)) : FI))⁻¹
  have hJ : (((dI D ^ (m + n) : Ideal (𝓞 D.host.E)) : FI)) = (A * B)⁻¹ := by
    rw [mul_inv, inv_inv, inv_inv, ← FractionalIdeal.coeIdeal_mul, ← pow_add]
  have hAB0 : A * B ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero ?_) (inv_ne_zero ?_) <;>
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero] <;> exact dI_ne_bot _
  have hmem : Z ∈ (A * B)⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff hAB0]
    intro w hw
    refine FractionalIdeal.mul_induction_on hw ?_ ?_
    · intro a ha b hb
      have ha' : star a ∈ A := star_mem_inv m ha
      obtain ⟨c, hc⟩ := Formalism.MainNotions.LatticeGluingRadicals.d_Lam_int hun (hv _ ha') (hv' _ hb)
      refine (FractionalIdeal.mem_one_iff _).2 ⟨c, ?_⟩
      show (c : D.host.E) = _
      rw [hc, LinearMap.map_smulₛₗ₂, LinearMap.map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, star_star,
        smul_eq_mul, smul_eq_mul, hZ]
      ring
    · intro x y hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
  rw [← hJ] at hmem
  obtain ⟨o, ho, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 hmem
  exact ⟨o, ho, e⟩
end Formalism.L2.SG.NGCut.LeadingMinorIntegrality
