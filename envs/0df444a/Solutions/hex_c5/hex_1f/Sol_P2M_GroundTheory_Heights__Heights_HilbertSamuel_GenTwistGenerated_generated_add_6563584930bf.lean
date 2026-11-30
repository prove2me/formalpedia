-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_generated_add_6563584930bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:08.581178+00:00
-- url     : https://prove2.me/submissions/9d97e703-a5d4-4082-ba3a-0fce9fb6d6a1

import Mathlib
import Definitions.hex_e9.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAmpleOfGenTwist
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Theorems.hex_1c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_locPart_mul_dbd453cbd873
import Theorems.hex_5d.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_mem_cechZc_zero_d5ff15cc778a
import Theorems.hex_00.hex_79.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cechD_mul_b0b1484d4a6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
variable {V : Ideal (MRingOver S ι)}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
theorem _root_.solution {a b : K → ℤ} (ha : KH.GeneratedV S V a) (hb : KH.GeneratedV S V b) :
    KH.GeneratedV S V (a + b) := by
  intro I
  obtain ⟨r, z, u, hz, hu, h1⟩ := ha I
  obtain ⟨r', z', u', hz', hu', h1'⟩ := hb I
  refine ⟨r * r', fun p J => z (finProdFinEquiv.symm p).1 J * z' (finProdFinEquiv.symm p).2 J,
    fun p => u (finProdFinEquiv.symm p).1 * u' (finProdFinEquiv.symm p).2, fun p => ?_, fun p => ?_, ?_⟩
  · refine mem_cechZc_zero (fun J => locPart_mul ?_ ?_) (cechD_mul ?_ ?_)
    · exact Submodule.mem_pi.mp (hz _).1 J (Set.mem_univ _)
    · exact Submodule.mem_pi.mp (hz' _).1 J (Set.mem_univ _)
    · exact LinearMap.mem_ker.mp (hz _).2
    · exact LinearMap.mem_ker.mp (hz' _).2
  · rw [neg_add]
    exact locPart_mul (hu _) (hu' _)
  · refine (Equiv.sum_comp finProdFinEquiv.symm
      (fun q : Fin r × Fin r' => u q.1 * u' q.2 * (z q.1 I * z' q.2 I))).trans ?_
    refine (Fintype.sum_prod_type _).trans ?_
    calc ∑ j, ∑ l, u j * u' l * (z j I * z' l I) = ∑ j, ∑ l, u j * z j I * (u' l * z' l I) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
            mul_mul_mul_comm (u j) (u' l) (z j I) (z' l I)
      _ = (∑ j, u j * z j I) * ∑ l, u' l * z' l I := (Finset.sum_mul_sum _ _ _ _).symm
      _ = 1 := (congrArg₂ (· * ·) h1 h1').trans
          (mul_one (1 : LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V)))
end GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated
