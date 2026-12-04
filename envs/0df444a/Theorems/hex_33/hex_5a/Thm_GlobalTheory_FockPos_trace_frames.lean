-- Prove2me | Theorems.hex_33.hex_5a.Thm_GlobalTheory_FockPos_trace_frames
-- name    : GlobalTheory.FockPos.trace_frames
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:58:31.574927+00:00
-- url     : https://prove2.me/theorems/335ae930-3993-53cd-a143-d809bc7581ec
-- title:
--   Fock Pos: trace frames
-- statement:
--   The Fock Pos construction uses the trace frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumRealRestrictionGaussianEntire.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockVacuumRealRestrictionGaussianEntire.lean#L80-L92

import Mathlib
import Definitions.hex_dc.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramAtPosDef
import Definitions.hex_b9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FockVacuumAnnihilationEquationRealCoordinates
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealSymplecticFormAlternatingInvariantDefinite
import Definitions.hex_2b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuumRealRestrictionGaussianEntire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FockPos

theorem GlobalTheory.FockPos.trace_frames {m n : ℕ} (GS B : Matrix (Fin n) (Fin n) ℂ) (GT B' : Matrix (Fin m) (Fin m) ℂ)
    (hB : Bᴴ * GS * B = 1) (hB' : B'ᴴ * GT * B' = 1) (Z Y : Matrix (Fin m) (Fin n) ℂ) :
    (GS⁻¹ * (B' * Y * B⁻¹)ᴴ * GT * (B' * Z * B⁻¹)).trace = ∑ a, ∑ b, Z a b * starRingEnd ℂ (Y a b) := by sorry
