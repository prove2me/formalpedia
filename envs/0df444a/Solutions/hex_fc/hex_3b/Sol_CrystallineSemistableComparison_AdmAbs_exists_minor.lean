-- Prove2me | solution 1 for CrystallineSemistableComparison.AdmAbs.exists_minor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T23:57:46.488793+00:00
-- url     : https://prove2.me/submissions/a5dcbd3f-a330-42cb-9896-3db06a3422d1

import Mathlib
import Theorems.hex_b3.hex_7b.Thm_P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5
import Definitions.hex_09.hex_6b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailAlt
import Definitions.hex_8c.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_AdmAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open CrystallineSemistableComparison CrystallineSemistableComparison.AdmAbs
variable {F : Type*} [Field F] {Γ : Type*} (σ : Γ → F →+* F) (S : Subring F) {X : Type*}
namespace CrystallineSemistableComparison.AdmAbs
theorem _root_.solution {r a : ℕ} (M : Matrix (Fin r) (Fin a) F) (hM : ∀ z : Fin a → F, M *ᵥ z = 0 → z = 0) :
    ∃ e : Fin a → Fin r, (M.submatrix e id).det ≠ 0 :=
  _root_.P2M_UpperTheory_Reformulated_B_Yra1_main__df938fc925c5 M hM
end CrystallineSemistableComparison.AdmAbs
