-- Prove2me | Theorems.hex_45.hex_d9.Thm_GlobalTheory_AdTh_IsONFr_mem_dom
-- name    : GlobalTheory.AdTh.IsONFr.mem_dom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:18:08.126799+00:00
-- url     : https://prove2.me/theorems/45d9bd23-5d42-577b-85ee-f5e9983120c4
-- title:
--   Is ONFr: mem dom
-- statement:
--   The Is ONFr construction uses the mem dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaReadingLinearInjectiveAtOrthonormalFrame.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaReadingLinearInjectiveAtOrthonormalFrame.lean#L36-L38

import Mathlib
import Definitions.hex_15.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaEqOfReal
import Definitions.hex_3d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermCColMulVec
import Definitions.hex_9f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThAHeisEntireLinearInjective
import Definitions.hex_f4.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_PointAssembly_Frames
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Theorems.hex_86.hex_41.Thm_GlobalTheory_Ker_ONBasis_mem_dom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh

theorem GlobalTheory.AdTh.IsONFr.mem_dom {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {x : Frame X.Ψ r}
    (hx : IsONFr X x) : x ∈ X.dom := by sorry
