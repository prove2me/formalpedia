-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.clean_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:44.572156+00:00
-- url     : https://prove2.me/submissions/0210c394-81d9-449d-b05c-301da966c781

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_a8.hex_10.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SymmetricFamilySpan
import Definitions.hex_49.hex_14.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Lemma44IdentityOfRawTail
import Theorems.hex_96.hex_bb.Thm_Formalism_MainNotions_ColumnSystems_Pf_C_mul_eq_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable (X : Loc) [Fact X.p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF X.p X.n') O] (w : O)
  (g : Matrix (Fin (X.m + 1)) (Fin (X.m + 1)) (WF X.p X.n'))
variable {X O w g}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {o o' : ℕ} (h : o ≤ o') {F : MvPolynomial ((X.TT × Bool) × Fin (X.m + 1)) (KK O)}
    (hF : IsCleanAwayFromPlane X O w g o F) : IsCleanAwayFromPlane X O w g o' F := by
  refine ⟨hF.1, ?_, hF.2.2⟩
  have h2 := hF.2.1
  rw [C_mul_eq_smul, inA_iff_wj w] at h2 ⊢
  have : (w ^ o') • F = (w ^ (o' - o)) • ((w ^ o) • F) := by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel h]
  rw [this]
  exact (wjSub w 0).smul_mem _ h2
end Formalism.MainNotions.ColumnSystems.Pf
