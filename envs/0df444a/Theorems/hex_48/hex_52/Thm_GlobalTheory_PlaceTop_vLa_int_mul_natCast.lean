-- Prove2me | Theorems.hex_48.hex_52.Thm_GlobalTheory_PlaceTop_vLa_int_mul_natCast
-- name    : GlobalTheory.PlaceTop.vLa_int_mul_natCast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T21:07:28.611421+00:00
-- url     : https://prove2.me/theorems/48527421-8423-5fb0-8ac8-f4ae239c0e66
-- title:
--   Place Top: v La int mul nat Cast
-- statement:
--   The Place Top construction uses the v La int mul nat Cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledThetaLatticeLeSupLatticeEveryWeight.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledThetaLatticeLeSupLatticeEveryWeight.lean#L17-L29

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBoundStatement
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RamifiedPrimeLossLeValuationPrimePowerStatement
import Definitions.hex_58.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightAssemblyClause
import Definitions.hex_82.hex_6b.Def_Formalism_LocalToGlobal_ProjectiveLattices_CrudeVal
import Definitions.hex_28.hex_15.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledThetaLatticeLeSupLatticeEveryWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PlaceTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.PullbackSections

theorem GlobalTheory.PlaceTop.vLa_int_mul_natCast {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) (n : ℕ)
    (hs : a * (n : 𝓞 K) ≠ 0) :
    vLa la ((a * (n : 𝓞 K) : 𝓞 K) : K) = vLa la (a : K) + vLa la (n : K) := by sorry
