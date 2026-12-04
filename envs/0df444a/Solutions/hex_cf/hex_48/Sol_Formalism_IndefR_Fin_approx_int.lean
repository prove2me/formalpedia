-- Prove2me | solution 1 for Formalism.IndefR.Fin.approx_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:35.864193+00:00
-- url     : https://prove2.me/submissions/5cb77f36-1b07-4d8a-927e-eff13fd42f95

import Definitions.hex_05.hex_22.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemOrth
import Definitions.hex_f3.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCoreApprox
import Definitions.hex_f6.hex_ab.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DecompositionAlmostEverywhere
import Definitions.hex_1e.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_dd.hex_b9.Thm_Formalism_IndefR_Fin_algebraMap_O
import Theorems.hex_17.hex_3f.Thm_Formalism_IndefR_Fin_coe_starO
import Theorems.hex_64.hex_72.Thm_Formalism_IndefR_Fin_val_emb_le
import Theorems.hex_46.hex_fd.Thm_Formalism_L2_S_Pv_PsiTrCore_exists_approx
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin
theorem _root_.solution (v : HeightOneSpectrum (𝓞 D.host.F)) (ι : D.host.E →ₐ[D.host.F] v.adicCompletion D.host.F)
    {z : Af D.host.F ⊗[D.host.F] D.host.E} (hz : z ∈ intAE D) :
    ∃ y : 𝓞 D.host.E, Valued.v (compV v ι z - ι (y : D.host.E)) < 1 ∧
      Valued.v (compV v ι (cF D z) - ι (star (y : D.host.E))) < 1 := by
  obtain ⟨n, hnv, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have hnl : v.intValuation n < 1 := (HeightOneSpectrum.intValuation_lt_one_iff_mem v n).2 hnv
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, y, rfl⟩ := hx
    obtain ⟨b, hb⟩ := Formalism.L2.S.Pv.PsiTrCore.exists_approx a (fun w => ha w) n hn0
    refine ⟨algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b * y, ?_, ?_⟩
    · rw [compV, Algebra.TensorProduct.lift_tmul]
      have : ι ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b * y : 𝓞 D.host.E) : D.host.E) =
          algebraMap D.host.F (v.adicCompletion D.host.F) (b : D.host.F) * ι (y : D.host.E) := by
        show ι ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b : D.host.E) * (y : D.host.E)) = _
        rw [algebraMap_O (D := D) b, map_mul, AlgHom.commutes]
      rw [this, ← sub_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (val_emb_le v ι y)) (lt_of_le_of_lt (hb v) hnl)
    · show Valued.v (compV v ι (a ⊗ₜ[D.host.F] star (y : D.host.E)) - _) < 1
      rw [compV, Algebra.TensorProduct.lift_tmul]
      have : ι (star ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b * y : 𝓞 D.host.E) : D.host.E)) =
          algebraMap D.host.F (v.adicCompletion D.host.F) (b : D.host.F) * ι (starO y : D.host.E) := by
        show ι (star ((algebraMap (𝓞 D.host.F) (𝓞 D.host.E) b : D.host.E) * (y : D.host.E))) = _
        rw [algebraMap_O (D := D) b, star_mul, mul_comm, map_mul, coe_starO,
          show star (algebraMap D.host.F D.host.E (b : D.host.F)) = algebraMap D.host.F D.host.E (b : D.host.F) from
          (D.sp.cm.fixed _).2 ⟨_, rfl⟩, AlgHom.commutes]
      rw [this, ← coe_starO, ← sub_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (val_emb_le v ι (starO y))) (lt_of_le_of_lt (hb v) hnl)
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero, show ((0 : 𝓞 D.host.E) : D.host.E) = 0 from rfl, map_zero, sub_zero, Valuation.map_zero]
      exact zero_lt_one
    · rw [map_zero, map_zero, show ((0 : 𝓞 D.host.E) : D.host.E) = 0 from rfl, star_zero, map_zero, sub_zero,
        Valuation.map_zero]
      exact zero_lt_one
  | add x y _ _ hx hy =>
    obtain ⟨a, ha1, ha2⟩ := hx
    obtain ⟨b, hb1, hb2⟩ := hy
    refine ⟨a + b, ?_, ?_⟩
    · rw [show ((a + b : 𝓞 D.host.E) : D.host.E) = (a : D.host.E) + (b : D.host.E) from rfl, map_add, map_add,
        show compV v ι x + compV v ι y - (ι (a : D.host.E) + ι (b : D.host.E)) =
        (compV v ι x - ι (a : D.host.E)) + (compV v ι y - ι (b : D.host.E)) by ring]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha1 hb1)
    · rw [show ((a + b : 𝓞 D.host.E) : D.host.E) = (a : D.host.E) + (b : D.host.E) from rfl, map_add, map_add,
        star_add, map_add, show compV v ι (cF D x) + compV v ι (cF D y) -
        (ι (star (a : D.host.E)) + ι (star (b : D.host.E))) = (compV v ι (cF D x) - ι (star (a : D.host.E))) +
        (compV v ι (cF D y) - ι (star (b : D.host.E))) by ring]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ha2 hb2)
  | neg x _ hx =>
    obtain ⟨a, ha1, ha2⟩ := hx
    refine ⟨-a, ?_, ?_⟩
    · rw [show ((-a : 𝓞 D.host.E) : D.host.E) = -(a : D.host.E) from rfl, map_neg, map_neg,
        show -compV v ι x - -ι (a : D.host.E) = -(compV v ι x - ι (a : D.host.E)) by ring, Valuation.map_neg]
      exact ha1
    · rw [show ((-a : 𝓞 D.host.E) : D.host.E) = -(a : D.host.E) from rfl, map_neg, map_neg, star_neg, map_neg,
        show -compV v ι (cF D x) - -ι (star (a : D.host.E)) = -(compV v ι (cF D x) - ι (star (a : D.host.E))) by ring,
        Valuation.map_neg]
      exact ha2
end Formalism.IndefR.Fin
