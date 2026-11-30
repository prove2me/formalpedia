-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ampleV_line_8a9ebf7c02bb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:57:59.248191+00:00
-- url     : https://prove2.me/submissions/9b91fdf2-3ac4-4721-ba90-2b22da866e73

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_ed.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModel
import Definitions.hex_3a.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_LiftModelLineInhabitant
import Theorems.hex_27.hex_49.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_cechH1_projectiveLine_subsingleton_d4aa295d32c0
import Theorems.hex_a5.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LineCech_generated_line_0c7317a7d3ee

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
open LineCech
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution (S : Type) [CommRing S] :
    KH.AmpleV S (⊥ : Ideal (MRingOver S (GlobalTheory (Fin 2)))) (fun _ => 1) := by
  refine ⟨1, le_rfl, generated_line S, fun e => ⟨(-e ()).toNat, fun c hc => cechH1_projectiveLine_subsingleton _ ?_⟩⟩
  show 0 ≤ e () + ((c * 1 : ℕ) • (1 : ℤ))
  rw [nsmul_eq_mul, mul_one, mul_one]
  omega
end GroundTheory.Heights₂.Heights.HilbertSamuel
