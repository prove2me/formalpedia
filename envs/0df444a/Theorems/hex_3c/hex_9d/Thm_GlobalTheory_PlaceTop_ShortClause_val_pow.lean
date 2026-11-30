-- Prove2me | Theorems.hex_3c.hex_9d.Thm_GlobalTheory_PlaceTop_ShortClause_val_pow
-- name    : GlobalTheory.PlaceTop.ShortClause.val_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:37:07.221907+00:00
-- url     : https://prove2.me/theorems/3c9d0b94-a8bb-5a5f-83d0-4ba069bde412
-- title:
--   Short Clause: val pow
-- statement:
--   The Short Clause construction uses the val pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledShortLatticeLeOfShortGeneratorBound.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ScaledShortLatticeLeOfShortGeneratorBound.lean#L21-L25

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_6f.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RamifiedPrimeLossLeValuationPrimePowerStatement
import Definitions.hex_df.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ThcAssembly
import Definitions.hex_46.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ScaledShortLatticeLeOfShortGeneratorBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.PlaceTop
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.L2.Pj GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory.PlaceTop.ShortClause

theorem GlobalTheory.PlaceTop.ShortClause.val_pow {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) (a : K) (n : ℕ) :
    vLa la (a ^ n) = n * vLa la a := by sorry
