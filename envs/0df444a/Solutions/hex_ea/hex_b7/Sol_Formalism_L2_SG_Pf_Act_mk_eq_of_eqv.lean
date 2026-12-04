-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Act.mk_eq_of_eqv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:54:27.725149+00:00
-- url     : https://prove2.me/submissions/58c4c259-1759-42f5-a7ea-44ee3829fe51

import Mathlib
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_e8.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LatSpanLeSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Act
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf Formalism.L2.SG.Saturated
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
namespace Formalism.L2.SG.Pf.Act
theorem _root_.solution {Λ Λ' : Submodule (𝓞 D.host.E) (VS D).V} {q p : GCar X u u' F0 F0' Λ Λ'}
    (hTR : ToTermRel X u u' F0 F0') (h : Relation.EqvGen (GRel X u u' F0 F0' Λ Λ') q p) :
    (TermDef.mk Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u') ⟨mapLF q.1.2 (lf D F0'), q.2.2.2.2⟩ :
      TermDef.TermQ Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u')) =
      TermDef.mk Λ (lf D F0) (TermDef.PD D Λ (lf D F0) u') ⟨mapLF p.1.2 (lf D F0'), p.2.2.2.2⟩ := by
  induction h with
  | rel x y hxy => exact Quot.sound (hTR Λ Λ' x y hxy)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
end Formalism.L2.SG.Pf.Act
