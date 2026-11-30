-- Prove2me | Theorems.hex_06.hex_f4.Thm_GlobalTheory_PointLattice_latUnip_map_mulVec
-- name    : GlobalTheory.PointLattice.latUnip_map_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:17:39.353442+00:00
-- url     : https://prove2.me/theorems/06f4770c-aed5-52bf-a76e-151213958b79
-- title:
--   Point Lattice: lat Unip map mul Vec
-- statement:
--   The Point Lattice construction uses the lat Unip map mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatUnipMapMulVec.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatUnipMapMulVec.lean#L19-L22

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatUnipMapMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.PointLattice
variable {E A n : Type} [Field E] [CommRing A] [Fintype n] [DecidableEq n]
omit [DecidableEq n]

theorem GlobalTheory.PointLattice.latUnip_map_mulVec (ι : E →+* A) (M : Matrix n n E) (y : n → E) :
    (fun i => ι ((M *ᵥ y) i)) = M.map ι *ᵥ fun i => ι (y i) := by sorry
