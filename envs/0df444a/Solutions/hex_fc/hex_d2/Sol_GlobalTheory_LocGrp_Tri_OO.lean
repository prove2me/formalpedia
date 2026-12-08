-- Prove2me | solution 1 for GlobalTheory.LocGrp.Tri.OO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T00:02:32.690362+00:00
-- url     : https://prove2.me/submissions/3bb8d34e-edc2-45a3-abf1-a10097163cd0

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_2a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupElementsJacobiBessel
import Theorems.hex_d0.hex_e9.Thm_GlobalTheory_LocGrp_row0
import Theorems.hex_a9.hex_f2.Thm_GlobalTheory_LocGrp_col0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LocGrp
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (F₀ : Frame k S₀.rank Y)
variable {p d F₀} {N : Matrix (Fin S.rank) (Fin S.rank) k}
namespace GlobalTheory.LocGrp
namespace Tri
theorem _root_.solution (h : Tri p d F₀ N) : (adj d.j0 ⬝ gA S).map p.π * N * d.j0.map p.π = 0 := by
  refine row0 (F₀ := F₀) (col0 (F₀ := F₀) ?_)
  ext i j
  exact h (Sum.inl i) (Sum.inl j) le_rfl
end Tri
end GlobalTheory.LocGrp
