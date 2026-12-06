-- Prove2me | Theorems.hex_02.hex_7d.Thm_GlobalTheory_HermFrame_inv_mul_eq_mul_inv_of_intertwine
-- name    : GlobalTheory.HermFrame.inv_mul_eq_mul_inv_of_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:09.572763+00:00
-- url     : https://prove2.me/theorems/027d1ff0-8084-51b2-abee-076d69b98a6f
-- title:
--   Herm Frame: inv mul eq mul inv of intertwine
-- statement:
--   The Herm Frame construction uses the inv mul eq mul inv of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L47-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubmatrixSchurComplementCompat.lean#L47-L57

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m m' t l n : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]

theorem GlobalTheory.HermFrame.inv_mul_eq_mul_inv_of_intertwine {A : Matrix m m ℂ} {A' : Matrix m' m' ℂ}
    {J : Matrix m m' ℂ} (hJ : Jᴴ * J = 1) (h : A * J = J * A') (hA : IsUnit A.det) :
    A⁻¹ * J = J * A'⁻¹ := by sorry
