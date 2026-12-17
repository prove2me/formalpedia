-- Prove2me | Theorems.hex_1f.hex_cf.Thm_GlobalTheory_ConsNumber_VertRoots_c1_rootOf_sub_mem
-- name    : GlobalTheory.ConsNumber.VertRoots.c1_rootOf_sub_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:15.382381+00:00
-- url     : https://prove2.me/theorems/1fcf79a6-8c0c-5807-9f18-617201bb2197
-- title:
--   Vert Roots: c1 root Of sub mem
-- statement:
--   The Vert Roots construction uses the c1 root Of sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernEvaluationCollapseVertical.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernEvaluationCollapseVertical.lean#L52-L61

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_76.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousCollapseQ
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RootLetterInjective
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernEvaluationCollapseVertical
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConsNumber GlobalTheory.ConsNumber.VertRoots
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} [Fact p.Prime] {hp : p.Prime}
  {W : ValuationSubring ℂ} {hW : (p : ℂ) ∈ W.nonunits} (z : AdmAt S κ hp hW) (jc : KW p →+* ℂ)

theorem GlobalTheory.ConsNumber.VertRoots.c1_rootOf_sub_mem (r : Rt D.what₂.Tau N) :
    (mdlOf z jc).Z.c1 (rootOf z jc (true, r)) - (mdlOf z jc).Z.c1 (rootOf z jc (false, r)) ∈
      Ideal.span (Set.range (mdlOf z jc).Z.cD) := by sorry
