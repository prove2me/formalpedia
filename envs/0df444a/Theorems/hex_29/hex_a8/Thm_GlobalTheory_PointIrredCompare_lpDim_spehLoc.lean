-- Prove2me | Theorems.hex_29.hex_a8.Thm_GlobalTheory_PointIrredCompare_lpDim_spehLoc
-- name    : GlobalTheory.PointIrredCompare.lpDim_spehLoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:40:40.552588+00:00
-- url     : https://prove2.me/theorems/29a81179-3dc7-572c-933f-64c09eb65cfe
-- title:
--   Point Irred Compare: lp Dim speh Loc
-- statement:
--   The Point Irred Compare construction uses the lp Dim speh Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ForallFieldIffForallSubgroup.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ForallFieldIffForallSubgroup.lean#L63-L73

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b7.hex_86.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_ReductionClauses
import Definitions.hex_01.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ForallFieldIffForallSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointIrredCompare
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.IndefiniteRowSideFullHecke.ReductionClauses
open scoped Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.PointIrredCompare.lpDim_spehLoc (p : Part A.CG) (w : PlE H) : A.lpDim (spehLoc N A p w) = p.a * p.d := by sorry
