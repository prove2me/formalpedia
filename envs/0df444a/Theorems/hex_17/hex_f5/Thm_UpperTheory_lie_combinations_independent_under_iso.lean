-- Prove2me | Theorems.hex_17.hex_f5.Thm_UpperTheory_lie_combinations_independent_under_iso
-- name    : UpperTheory.lie_combinations_independent_under_iso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:30:18.283789+00:00
-- url     : https://prove2.me/theorems/17f5ec9b-d3cb-576e-a605-8d8cbe352095
-- title:
--   Upper Theory: lie combinations independent under iso
-- statement:
--   The Upper Theory construction uses the lie combinations independent under iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieCombinationsIndependentUnderIso.lean#L11-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieCombinationsIndependentUnderIso.lean#L11-L23

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_a0.hex_b6.Def_Development_AutomorphicArithmetic_DivisorFrames_LieCombinationsIndependentUnderIso
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare

theorem UpperTheory.lie_combinations_independent_under_iso :
    ∀ (K : Type) [Field K] (A A' : Over (Sp K)) [GrpObj A] [GrpObj A'] [IsCommMonObj A] [IsCommMonObj A'] (e : A ≅ A'), IsMonHom e.hom → ∀ (g m : ℕ) (b : Fin g → (epsR K ⟶ A)) (u : Fin m → Fin g → K) (w : Fin m → (epsR K ⟶ A)), IsLieBasis b → LinearIndependent K u → (∀ i, IsLieComb (u i) b (w i)) → Indep (fun i => w i ≫ e.hom) := by sorry
