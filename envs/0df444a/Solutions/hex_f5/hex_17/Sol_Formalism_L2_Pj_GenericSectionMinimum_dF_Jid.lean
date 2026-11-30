-- Prove2me | solution 1 for Formalism.L2.Pj.GenericSectionMinimum.dF_Jid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:32:37.427234+00:00
-- url     : https://prove2.me/submissions/e389823a-8a92-4eca-80fe-d5b8afc284a6

import Definitions.hex_66.hex_f4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PowMapMemOfPowMulMem
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Definitions.hex_b5.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_SumT0MulRatioEqOne
import Theorems.hex_16.hex_5c.Thm_Formalism_L2_Pj_GenericSectionMinimum_dF_isDer
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_c5.Thm_Formalism_L2_Pj_GenericSectionMinimum_IsDer_der_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_91.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sfr_succ_mem_Jid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.GenericSectionMinimum
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL) (l : Fin N)
namespace Formalism.L2.Pj.GenericSectionMinimum
theorem _root_.solution {x : Frac0 X la w} (hx : x ∈ Jid X la w) : dF X la w l x ∈ Jid X la w := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have e : dF X la w l (sfr X la w i.succ) = -(sfr X la w i.succ * ⟨frac X la w 1 (emb X la N (X.inc wL (w l))),
        mem_Frac0_emb X la w l⟩) := by
      apply Subtype.ext
      show dL X la w l (frac X la w 1 (sec X la w i.succ)) = -(frac X la w 1 (sec X la w i.succ) *
        frac X la w 1 (emb X la N (X.inc wL (w l))))
      rw [dL_frac, dR_sec, if_neg (Fin.succ_ne_zero i), map_zero, zero_sub, frac_mul, Nat.cast_one, one_mul,
        mul_comm (emb X la N _)]
    rw [e]
    exact neg_mem (Ideal.mul_mem_right _ _ (sfr_succ_mem_Jid X la w i))
  | zero => rw [(dF_isDer X la w l).der_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [(dF_isDer X la w l).add]; exact Ideal.add_mem _ hx hy
  | smul a x hx0 hx =>
    rw [smul_eq_mul, (dF_isDer X la w l).mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx0)
end Formalism.L2.Pj.GenericSectionMinimum
