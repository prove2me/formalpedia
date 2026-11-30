-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.GmSepPf.gamma_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:45.739082+00:00
-- url     : https://prove2.me/submissions/509bd850-ea60-4292-a754-88a96ddbd32e

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Theorems.hex_ca.hex_f9.Thm_LateralTheory_E_H2CurveOrder_GmSepPf_lineMap_inj
import Theorems.hex_1b.hex_6c.Thm_LateralTheory_E_H2CurveOrder_GmSepPf_lineMap_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.GmSepPf
namespace LateralTheory.E.H2CurveOrder.GmSepPf
theorem _root_.solution (V : Scheme.{0}) (S : Sieve V) (hS : S ∈ Scheme.etaleTopology V) (a b : Γ(V, ⊤))
    (h : ∀ (W : Scheme.{0}) (g : W ⟶ V), S.arrows g → g.appTop a = g.appTop b) : a = b := by
  have : Scheme.etaleTopology.{0}.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le Scheme.etaleTopology_le_proetaleTopology
  have hsh := GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.etaleTopology.{0})
    (yoneda.obj (Spec (CommRingCat.of (Polynomial ℤ))))
  apply lineMap_inj
  refine (hsh S hS).isSeparatedFor.ext (fun W g hg => ?_)
  change g ≫ lineMap V a = g ≫ lineMap V b
  rw [lineMap_nat, lineMap_nat, h W g hg]
end LateralTheory.E.H2CurveOrder.GmSepPf
