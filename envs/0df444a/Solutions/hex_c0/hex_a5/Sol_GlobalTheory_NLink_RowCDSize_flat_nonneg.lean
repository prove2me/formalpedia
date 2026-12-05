-- Prove2me | solution 1 for GlobalTheory.NLink.RowCDSize.flat_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:00:12.721276+00:00
-- url     : https://prove2.me/submissions/1084bb8d-b255-4037-a00a-e467bb2b9993

import Mathlib
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_8c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableFromDataRowBRowEntries
import Definitions.hex_34.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalBoundTableRowsCDAdmissible
import Theorems.hex_4c.hex_52.Thm_GlobalTheory_NLink_RowBSize_one_le_Lg
import Theorems.hex_97.hex_93.Thm_GlobalTheory_NLink_RowCDSize_etaP_nonneg
import Theorems.hex_7c.hex_f0.Thm_GlobalTheory_NLink_RowCDSize_placeWeight_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
open GlobalTheory GlobalTheory.NLink GlobalTheory.NLink.RowCDSize
open Classical
theorem solution {D : D7} (L : SizeData₂ D) (bd : Prop) (l : ℕ) : 0 ≤ flat L bd l := by
  unfold flat
  have := placeWeight_nonneg L
  have := etaP_nonneg L
  have := L.Sc_pos
  have := RowBSize.one_le_Lg L
  have h1 : 0 ≤ (TwistedPlaces.wP L + TwistedPlaces.eta₃ L) / l := by positivity
  have h2 : 0 ≤ TwistedPlaces.eta₃ L * (if bd then (1:ℝ) else 0) := by split_ifs <;> simp [*]
  linarith
