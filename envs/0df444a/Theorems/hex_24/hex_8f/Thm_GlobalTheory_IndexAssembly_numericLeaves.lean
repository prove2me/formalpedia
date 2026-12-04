-- Prove2me | Theorems.hex_24.hex_8f.Thm_GlobalTheory_IndexAssembly_numericLeaves
-- name    : GlobalTheory.IndexAssembly.numericLeaves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:57:55.985541+00:00
-- url     : https://prove2.me/theorems/248f9ed8-56b4-5355-9fc4-51b39bc3c0da
-- title:
--   Index Assembly: numeric Leaves
-- statement:
--   The Index Assembly construction uses the numeric Leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeLeScaleOfPowBound.lean#L234-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeLeScaleOfPowBound.lean#L234-L244

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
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
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {T : Core D} {EX : ErrX D} {Tp : ParamsT D L Pm} {hK : DV.KapDef D} [StarRing (𝓞 D.host.E)]
  {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
  {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj S P c} {ι : Bs.J → ℕ}

theorem GlobalTheory.IndexAssembly.numericLeaves (h : RunTie T EX Tp hK O ι) (hN : NumTie Tp hK O) (hR : SizeRows Tp hK) (hC : ConstC c)
    (hB : ConstBad c) (hx : 3 * c.C ≤ L.sc.x) : LeafPage O ∧ LeafSizes O ∧ LeafX O ∧ LeafBad O := by sorry
