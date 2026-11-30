-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_flag_stabilizer_a7de932f1c2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:30:37.623432+00:00
-- url     : https://prove2.me/submissions/13712c0b-79fc-47d5-8c16-62f862367efc

import Definitions.hex_f9.hex_d3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_ExistsDecompOrthIsotropicPlus
import Definitions.hex_67.hex_80.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_LatticeClassesOfLiftTransitivity
import Theorems.hex_b2.hex_4b.Thm_P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_mem_isom_fc4d565584b2
import Theorems.hex_53.hex_ef.Thm_P2M_Formalism_MainNotions_BridgeLemma__extendByIdentity_symm_fix_orth_0a8dd4001579
import Theorems.hex_a3.hex_58.Thm_P2M_Formalism_MainNotions_BridgeLemma__isotropic_le_orth_range_cb359ef0da80
import Theorems.hex_67.hex_85.Thm_P2M_Formalism_MainNotions_BridgeLemma__partial_isotropic_le_c710687cad7d
import Theorems.hex_62.hex_52.Thm_P2M_Formalism_MainNotions_BridgeLemma__z_mem_orth_range_763cc966fa1f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open NumberField Module Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticesTheory Formalism.ThetaLiftIndependence.LatticeLiftIndependence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u : D.what₂.Word) (F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E))
  (he : F0.e = D.sp.hypE) (hz : F0.z = D.zmOf u)
include he hz
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (γ : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) (hγ : γ ∈ isom (D.sp.X 0).hT) :
    extendByIdentity D γ ∈ stabF D F0 := by
  have hfix : ∀ y ∈ F0.X, (extendByIdentity D γ).symm y = y :=
    fun y hy => extendByIdentity_symm_fix_orth D γ y (isotropic_le_orth_range D u F0 he hy)
  refine ⟨extendByIdentity_mem_isom D γ hγ, fun j => ?_, ?_⟩
  · ext x
    rw [Submodule.mem_map_equiv]
    constructor
    · intro h
      have e : (extendByIdentity D γ).symm x = x := (extendByIdentity D γ).symm.injective (hfix _ (partial_isotropic_le F0 j h))
      rwa [e] at h
    · intro h
      rw [hfix x (partial_isotropic_le F0 j h)]
      exact h
  · rw [← LinearEquiv.eq_symm_apply]
    exact (extendByIdentity_symm_fix_orth D γ _ (z_mem_orth_range D u F0 hz)).symm
end Formalism.MainNotions.BridgeLemma₂
