-- Prove2me | solution 1 for GlobalTheory.MetaplecticScalarDeriv.lintegral_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:29:24.309248+00:00
-- url     : https://prove2.me/submissions/d811eb3e-1134-434f-8080-a6f656cb7aba

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_24.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHasDerivAtZeroOfMapAddMulStatement
import Definitions.hex_01.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoSlopeMetaplecticLiftSchwartzStatement
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalarStatement
import Definitions.hex_9b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzOneParameterGroupFormula
import Theorems.hex_cd.hex_55.Thm_GlobalTheory_MetaplecticScalarDeriv_lintegral_sq_eq
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.MetaplecticScalarDeriv
open MeasureTheory Filter Topology GlobalTheory.RealWeil
namespace GlobalTheory.MetaplecticScalarDeriv
theorem _root_.solution (l : Type) [Fintype l] (U : L2 l ≃ₗᵢ[ℂ] L2 l) (S : Sch l →L[ℂ] Sch l)
    (h4 : ∀ f : Sch l, U (f.toLp 2) = (S f).toLp 2) (h : Sch l) :
    ∫⁻ x, ‖S h x‖ₑ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 := by
  rw [lintegral_sq_eq, lintegral_sq_eq]
  congr 1
  have hn : ‖((S h).toLp 2 : L2 l)‖ = ‖(h.toLp 2 : L2 l)‖ := by rw [← h4, U.norm_map]
  rw [Lp.norm_def, Lp.norm_def] at hn
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 hn
end GlobalTheory.MetaplecticScalarDeriv
