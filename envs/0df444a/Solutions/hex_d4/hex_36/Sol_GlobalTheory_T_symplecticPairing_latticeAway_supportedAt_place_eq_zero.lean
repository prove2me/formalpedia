-- Prove2me | solution 1 for GlobalTheory.T.symplecticPairing_latticeAway_supportedAt_place_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:02:29.537747+00:00
-- url     : https://prove2.me/submissions/601e694e-de2f-4e9b-891b-4f002aca8117

import Mathlib
import Definitions.hex_96.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplecticPairingLatticeAwaySupportedAtPlaceEqZe
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymplecticPairingLatticeAwaySupportedAtPlaceEqZeStatement
import Theorems.hex_f9.hex_ae.Thm_GlobalTheory_FinPl_OffSympl_symplO_off_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.FinPl
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : SplitPt D k) (S T : HSp D) (MS : Set (Fin S.rank → D.host.E)) (MT : Set (Fin T.rank → D.host.E)) (P : Pl D → Prop), ¬ P p.v → ∀ u ∈ latO S T MS MT P, ∀ x : WO S T, (∀ i j, (p.e + cA D p.e) * x i j = x i j) → symplO S T u x = 0 := by
  first | exact @GlobalTheory.FinPl.OffSympl.symplO_off_eq_zero | exact GlobalTheory.FinPl.OffSympl.symplO_off_eq_zero | (intros; apply GlobalTheory.FinPl.OffSympl.symplO_off_eq_zero <;> assumption)
end _root_.GlobalTheory.T
