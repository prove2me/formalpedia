-- Prove2me | solution 1 for Formalism.L2.Col.clT_stab0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:46:28.321072+00:00
-- url     : https://prove2.me/submissions/738eeb57-ec4e-4d2e-9c32-3d59bd28fe74

import Definitions.hex_59.hex_8e.Def_Formalism_LocalToGlobal_Columns_XiFirstLawAllLevels
import Definitions.hex_d0.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UnfoldEquiv
import Definitions.hex_c9.hex_c8.Def_Formalism_LocalToGlobal_Columns_ChainLawXiTgt
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_37.hex_3c.Thm_Formalism_L2_Col_ciMem_stdAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n : ℕ} {κ : Sp E n ≃ₗ[E] Sp E n} (hκ : κ ∈ GLint E n P) :
    κ ∈ stabL E (n + 0) (LocE.lamY P q n 0 (fun i => i + 1)) := by
  intro x
  have e : ∀ y : Sp E (n + 0), y ∈ LocE.lamY P q n 0 (fun i => i + 1) ↔ y ∈ stdAt E n P := by
    intro y
    unfold LocE.lamY
    rw [ciMem_sclLat, ciMem_stdAt]
    refine forall_congr' fun l => ?_
    unfold LocE.scE
    rw [if_pos (show l.1 < n from l.2), zpow_zero, inv_one, one_mul]
  rw [e, e]
  exact hκ x
end Formalism.L2.Col
