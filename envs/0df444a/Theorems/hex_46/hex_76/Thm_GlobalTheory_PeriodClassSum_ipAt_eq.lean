-- Prove2me | Theorems.hex_46.hex_76.Thm_GlobalTheory_PeriodClassSum_ipAt_eq
-- name    : GlobalTheory.PeriodClassSum.ipAt_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:32:58.153178+00:00
-- url     : https://prove2.me/theorems/4676deb4-546f-545c-8fab-3df0b619136f
-- title:
--   Period Class Sum: ip At eq
-- statement:
--   The Period Class Sum construction uses the ip At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingFormsLat.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/IsClassSumPairingFormsLat.lean#L74-L80

import Mathlib
import Definitions.hex_19.hex_9d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodPairingUnitLattice
import Definitions.hex_10.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_ColumnAvoidanceConditions
import Definitions.hex_40.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MinkowskiBoundComapLattice
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeExtensionAlongFieldEmbeddingDuals
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_da.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingFormsLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeriodClassSum
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke
open scoped Matrix ComplexOrder
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok)

theorem GlobalTheory.PeriodClassSum.ipAt_eq (v : InfinitePlace K) (φ ψ : S.D → S.V) :
    S.ipAt h v φ ψ = @wForm _ _ h.fintypeCl _ (S.toCSD h).wt (S.gramV.map v.embedding) (coordAt S v φ) (coordAt S v ψ) := by sorry
