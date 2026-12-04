-- Prove2me | solution 1 for Formalism.L2.Host.T_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:42:30.72884+00:00
-- url     : https://prove2.me/submissions/3c7dd99b-0d6d-478b-b09f-91f2c6743b24

import Definitions.hex_1f.hex_64.Def_Formalism_LocalToGlobal_UnitaryNorms_RamificationIdxEqOneOfNotDvd
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_33.hex_86.Def_Formalism_LocalToGlobal_UnitaryNorms_UnramT
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Ideal
open Formalism Formalism.L2 Formalism.L2.Host
open Formalism.BasicNotions Formalism.L2.Forms
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.Host
theorem _root_.solution (A : AtTTied u) (v : (D.mem u).A.vT) :
    ¬ (D.mem u).A.T ∣ D.host.condN := by
  have : Fact (D.mem u).A.T.Prime := ⟨(D.mem u).A.T_prime⟩
  have : CharP ((D.mem u).A.Fv v) (D.mem u).A.T := charP_of_card_eq_prime ((D.mem u).A.card_Fv v)
  have hN : ¬ (D.mem u).A.T ∣ D.host.QS * D.host.q * D.host.d * (D.host.g 0 * D.host.g 1) ^ 2 := by
    intro hd
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton'.mp A.piU_cong
    have h2 := congrArg (A.res v) hk
    rw [map_mul, map_sub, A.res_pi, map_one, map_natCast, (CharP.cast_eq_zero_iff _ (D.mem u).A.T _).2 hd,
      mul_zero, zero_sub] at h2
    exact one_ne_zero (neg_eq_zero.mp h2.symm)
  exact fun h => hN (Dvd.dvd.mul_right h _)
end Formalism.L2.Host
