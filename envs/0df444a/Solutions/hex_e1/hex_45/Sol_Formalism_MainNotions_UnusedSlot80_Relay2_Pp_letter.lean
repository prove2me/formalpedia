-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.Relay2.Pp_letter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:33:44.184905+00:00
-- url     : https://prove2.me/submissions/c453485d-0710-4b64-9479-996dc7f56ebe

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_6b.hex_24.Thm_P2M_Formalism_MainNotions_UnusedSlot80_Relay2_InN_i_letter_36a932d20617
import Theorems.hex_64.hex_6b.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_Pp_ind
import Theorems.hex_7b.hex_23.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__D_pow_letter_b4da422a7ba6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.Relay2
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
open Formalism.MainNotions.UnusedSlot80.PhiPowers
namespace Formalism.MainNotions.UnusedSlot80.Relay2
theorem _root_.solution (T : LocLat G Qp LL O) (c : ZMod n) (e : ℕ) :
    ∀ y ∈ Formalism.MainNotions.ArcLiftingSetup.Pp W T c e, (letE (c + (e : ZMod n)) : LetA O n) • y = y := by
  refine Pp_ind W T c e _ (smul_zero _) (fun x y hx hy => by rw [smul_add, hx, hy])
    (fun x hx => by rw [smul_neg, hx]) ?_
  intro a _ x hx
  rw [smul_comm, φD_pow_letter W T c x (InNΔi_letter W T c hx) e]
end Formalism.MainNotions.UnusedSlot80.Relay2
