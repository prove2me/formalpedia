-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.Growth.gr_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T18:38:58.909965+00:00
-- url     : https://prove2.me/submissions/30768c61-645e-4c9d-b31e-52dbbc635b40

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_53.hex_36.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_HilbertModerateGrowthUnnormalizedSlash
import Theorems.hex_bc.hex_ff.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_add
import Theorems.hex_7e.hex_ad.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_mul
import Theorems.hex_25.hex_15.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_const
import Theorems.hex_4a.hex_d3.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_smul
import Theorems.hex_75.hex_2b.Thm_GlobalTheory_HilbertThetaSeries_Growth_hilbertModerateGrowth_unnormalizedSlash
import Theorems.hex_cd.hex_e2.Thm_GlobalTheory_HilbertThetaSeries_Growth_gr_sl
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_37.hex_79.Thm_Formalism_L2_SG_TermOp_Vanish_gr_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_7e.hex_a8.Thm_GlobalTheory_SS_Dil_gr_add
import Theorems.hex_1d.hex_6e.Thm_GlobalTheory_SS_Dil_gr_mul
import Theorems.hex_d5.hex_9b.Thm_WlocSk_PtD_gr_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.Growth
open UpperHalfPlane hiding I
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.Growth
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (f g : Hn F → ℂ) (c : ℂ), Gr f → Gr g → Gr (f + g) ∧ Gr (c • f) ∧ Gr (f * g) ∧ Gr (1 : Hn F → ℂ) ∧ Gr (0 : Hn F → ℂ) ∧ ∀ h : GL (Fin 2) (InfinitePlace F → ℝ), Pos h → Gr (sl0 k h f) ∧ Gr (sl k h f) :=
  fun _ _ _ k _ _ c hf hg =>
    ⟨gr_add hf hg, gr_smul c hf, gr_mul hf hg, gr_const 1, gr_const 0, fun h _ => ⟨hilbertModerateGrowth_unnormalizedSlash k h hf, gr_sl k h hf⟩⟩
end GlobalTheory.HilbertThetaSeries.Growth
