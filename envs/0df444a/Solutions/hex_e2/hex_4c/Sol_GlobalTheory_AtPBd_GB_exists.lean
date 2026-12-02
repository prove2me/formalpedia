-- Prove2me | solution 1 for GlobalTheory.AtPBd.GB.exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:43.848615+00:00
-- url     : https://prove2.me/submissions/4d030f7d-f568-439c-9a6d-3be514639bf7

import Mathlib
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapInclKMemTwCentResOne
import Definitions.hex_c7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedNormProductIterateTwistedConj
import Definitions.hex_b4.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigIterateApply
import Definitions.hex_69.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigResIterateEqSelf
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitNormBounds
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AtPBd
variable {p : ℕ} [Fact p.Prime]
variable (G : HTGroup p) (r : ℕ)
namespace GlobalTheory.AtPBd
namespace GB
theorem _root_.solution (g : Gr G r) : ∃ c : ℝ, 1 ≤ c ∧ GB G r g c := by
  let a : ℝ := ∑ i, ∑ j, ‖((g.1 : Matrix (Fin 1) (Fin 1) (Qr p r)).map (Qr p r).val) i j‖
  let b : ℝ := ∑ w, ∑ i, ∑ j,
    ‖((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) r)).map (GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r)) i j‖
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  refine ⟨1 + a + b, by linarith, fun i j => ?_, fun w i j => ?_⟩
  · have h1 : ‖((g.1 : Matrix (Fin 1) (Fin 1) (Qr p r)).map (Qr p r).val) i j‖ ≤ a :=
      (Finset.single_le_sum (f := fun j => ‖((g.1 : Matrix (Fin 1) (Fin 1) (Qr p r)).map (Qr p r).val) i j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖((g.1 : Matrix (Fin 1) (Fin 1) (Qr p r)).map (Qr p r).val) i j‖)
        (fun _ _ => by positivity) (Finset.mem_univ i))
    linarith
  · have h1 : ‖((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) r)).map
        (GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r)) i j‖ ≤ b :=
      ((Finset.single_le_sum (f := fun j => ‖((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) r)).map
          (GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r)) i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, ‖((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) r)).map
          (GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r)) i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans
        (Finset.single_le_sum (f := fun w => ∑ i, ∑ j, ‖((g.2 w : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) r)).map
          (GlobalTheory.LKRes.Model.mulMap p (G.Fw w) r)) i j‖) (fun _ _ => by positivity) (Finset.mem_univ w))
    linarith
end GB
end GlobalTheory.AtPBd
