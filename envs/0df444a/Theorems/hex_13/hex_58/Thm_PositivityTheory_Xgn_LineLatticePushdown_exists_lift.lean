-- Prove2me | Theorems.hex_13.hex_58.Thm_PositivityTheory_Xgn_LineLatticePushdown_exists_lift
-- name    : PositivityTheory.Xgn.LineLatticePushdown.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:54:20.563596+00:00
-- url     : https://prove2.me/theorems/1358892c-85cb-4262-8c9d-27d60316d9df
-- title:
--   Line Lattice Pushdown: exists lift
-- statement:
--   The Line Lattice Pushdown construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LineLatticeProperPushdown.lean#L11-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/LineLatticeProperPushdown.lean#L11-L51

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
import Definitions.hex_2d.hex_0e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LineLatticeGeneratorCodimOne
import Definitions.hex_f4.hex_c5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LineLatticeProperPushdown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LineLatticePushdown

theorem PositivityTheory.Xgn.LineLatticePushdown.exists_lift {X X' : Scheme.{0}} {Ω' : Type} [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X')
    (f : X' ⟶ X) [IsProper f] (V : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Algebra V Ω']
    [IsFractionRing V Ω'] (z : Spec (CommRingCat.of V) ⟶ X)
    (w : ξ' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap V Ω')) ≫ z) :
    ∃ p' : Cpt ξ', f p'.1 = z (IsLocalRing.closedPoint V) ∧
      ∀ a ∈ regAt ξ' p', ∃ v : V, algebraMap V Ω' v = a := by sorry
