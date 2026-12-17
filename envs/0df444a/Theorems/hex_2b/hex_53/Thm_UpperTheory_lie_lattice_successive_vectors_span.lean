-- Prove2me | Theorems.hex_2b.hex_53.Thm_UpperTheory_lie_lattice_successive_vectors_span
-- name    : UpperTheory.lie_lattice_successive_vectors_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:34:54.197744+00:00
-- url     : https://prove2.me/theorems/2b531c04-a748-5ffa-8f24-157dc4831d7f
-- title:
--   Upper Theory: lie lattice successive vectors span
-- statement:
--   The Upper Theory construction uses the lie lattice successive vectors span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieLatticeSuccessiveVectorsSpan.lean#L61-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LieLatticeSuccessiveVectorsSpan.lean#L61-L127

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_8a.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorusExt
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepIdeal
import Definitions.hex_31.hex_6c.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeSuccessiveVectorsSpan
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.FlatDegreeCompare
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieRead

theorem UpperTheory.lie_lattice_successive_vectors_span :
    ∀ (D : D7) (O : GlobalTheory.Mean4O.Setup D) (K : Type) [Field K] [NumberField K] (F : GlobalTheory.LieHt.SemiFib K), F.P₀.g = (GlobalTheory.ShFam.Pad.letters O.S.Dw).length → GlobalTheory.LieHt.Full F.lieLat → ∀ ρ : D.host.E →+* ℂ, LinearIndependent K (fun i : Fin (O.S.Dw.mult ρ) => GlobalTheory.LieRead.stepVec O F ρ i) ∧ GlobalTheory.LieRead.stepLat O F ρ (O.S.Dw.mult ρ) = F.lieLat ⊓ (Submodule.span K (Set.range fun i : Fin (O.S.Dw.mult ρ) => GlobalTheory.LieRead.stepVec O F ρ i)).restrictScalars (𝓞 K) ∧ (GlobalTheory.LieRead.stepLat O F ρ (O.S.Dw.mult ρ)).FG ∧ Submodule.span K (Set.range fun i : Fin (O.S.Dw.mult ρ) => GlobalTheory.LieRead.stepVec O F ρ i) = Submodule.span K (GlobalTheory.LieRead.stepLat O F ρ (O.S.Dw.mult ρ) : Set (Fin F.P₀.g → K)) := by sorry
