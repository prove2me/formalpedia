-- Prove2me | Theorems.hex_3f.hex_95.Thm_GlobalTheory_LieFilt_IntForm_mul_apply_blockUni
-- name    : GlobalTheory.LieFilt.IntForm.mul_apply_blockUni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:01:49.411597+00:00
-- url     : https://prove2.me/theorems/3f955f51-65f2-5687-ab07-4f97173770a1
-- title:
--   Int Form: mul apply block Uni
-- statement:
--   The Int Form construction uses the mul apply block Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocal.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixRegularAdaptedLocal.lean#L92-L102

import Mathlib
import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_e6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRegularAdaptedLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula Formalism.L2.Pj GlobalTheory GlobalTheory.ArInt GlobalTheory.VB GlobalTheory.CovTest GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.TwoLat GlobalTheory.OrthFilt GlobalTheory.VdmRec GlobalTheory.TrueGeo
open GlobalTheory.LieVB (omega)
open GlobalTheory.LocM (tanEv)
open Formalism.MainNotions.DIV.Cons (intO)
open scoped Classical
open GlobalTheory.LieFilt
set_option autoImplicit false
open GlobalTheory GlobalTheory.LieFilt GlobalTheory.LieFilt.IntForm
variable {κ : Type} [Fintype κ] (bl : κ → ℕ)

theorem GlobalTheory.LieFilt.IntForm.mul_apply_blockUni {R : Type} [CommRing R] {α : Type} (P : Matrix α κ R) {N : Matrix κ κ R}
    (hN : BlockUni bl N) (k : ℕ) (a : α) (z' : κ) (hz : bl z' ≤ k) :
    (P * N) a z' = (∑ y : {y // bl y < k}, P a y * N y z') + if bl z' < k then 0 else P a z' := by sorry
