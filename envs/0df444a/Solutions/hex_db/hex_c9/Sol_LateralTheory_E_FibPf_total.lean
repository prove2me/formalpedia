-- Prove2me | solution 1 for LateralTheory.E.FibPf.total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:17.95245+00:00
-- url     : https://prove2.me/submissions/e2e82768-d01c-4fa5-bce3-0373146d78eb

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_5e.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_FibClosed
import Theorems.hex_55.hex_56.Thm_LateralTheory_E_t_E2Cut_eqv_of
import Theorems.hex_2c.hex_08.Thm_LateralTheory_E_t_E2Cut_qcqs_of
import Theorems.hex_19.hex_bf.Thm_LateralTheory_E_t_E2Cut_unit_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.FibPf
namespace LateralTheory.E.FibPf
theorem _root_.solution (H : Hyp) (h0 : HZero) (hA : AICAcyc) (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A] (hq : IsUnit (q : A))
    {Z S : Scheme.{0}} (c : Z ⟶ S) (p : S ⟶ Spec (CommRingCat.of A)) [QuasiCompact p] [QuasiSeparated p] [QuasiCompact c]
    [QuasiSeparated c] (hZ : AICSch Z) (hS : AICSch S) : Eqv _ (sch.map c) (tw q i) := by
  obtain ⟨_, _⟩ := qcqs_of p
  obtain ⟨_, _⟩ := qcqs_of (c ≫ p)
  have : IsIntegral Z := hZ.1
  have : ConnectedSpace Z := inferInstance
  exact eqv_of H.a9 _ (h0 H q c hS this (unit_of hq p) i)
    (fun n hn => hA H q Z hZ (unit_of hq (c ≫ p)) n i hn) (fun n hn => hA H q S hS (unit_of hq p) n i hn)
end LateralTheory.E.FibPf
