-- Prove2me | Theorems.hex_2a.hex_d0.Thm_GlobalTheory_RowLatXS_xlam_eq_span_scaled
-- name    : GlobalTheory.RowLatXS.xlam_eq_span_scaled
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T07:25:20.945771+00:00
-- url     : https://prove2.me/theorems/2ad0d5cb-fc61-504a-b260-5d4884ca8477
-- title:
--   Row Lat XS: xlam eq span scaled
-- statement:
--   The Row Lat XS construction uses the xlam eq span scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicPartEqSpanScaledFrameUnitriangular.lean#L22-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicPartEqSpanScaledFrameUnitriangular.lean#L22-L49

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
import Definitions.hex_e1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FractionalIdealEqOfLocalSpansEqStatement
import Definitions.hex_6b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagCoeffIdealOfLatticeFgAndMemIffStatement
import Definitions.hex_bf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmulStatement
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanCoefficientIdealEqSpanFrameScaleStatement
import Definitions.hex_b8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicPartEqSpanScaledFrameUnitriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowLatXS

theorem GlobalTheory.RowLatXS.xlam_eq_span_scaled : ∀ (D : D7) (T : D.host.E) (G : LFlag (VS D) D.R.rS T) (Z : LocDat D) (A : ∀ p : PlF D, LocNG.FrameD (locH Z p) D.R.rS), (∀ p, (A p).f = fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) → ∀ Λ : LV D, Submodule.IsLattice D.host.E Λ → (∀ p, ∃ n ∈ (A p).N, ∃ L, (A p).IsInner L ∧ lattice₂ D Z.M p Λ = LocNG.img n ((A p).LamStd L)) → ∃ e' : Fin D.R.rS → (VS D).V, (∀ a, e' a - G.fl.e a ∈ G.fl.Xa a.val) ∧ XLam Λ G = Submodule.span (𝓞 D.host.E) {y | ∃ (a : Fin D.R.rS) (x : D.host.E), x ∈ (ddS D ^ (-((D.R.rS : ℤ) - (a : ℕ))) : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ∧ y = x • e' a} := by sorry
