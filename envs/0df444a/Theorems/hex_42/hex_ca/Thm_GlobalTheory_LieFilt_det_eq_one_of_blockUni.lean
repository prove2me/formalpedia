-- Prove2me | Theorems.hex_42.hex_ca.Thm_GlobalTheory_LieFilt_det_eq_one_of_blockUni
-- name    : GlobalTheory.LieFilt.det_eq_one_of_blockUni
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:53:13.744966+00:00
-- url     : https://prove2.me/theorems/42ca9b24-d2e5-5cc4-bf0a-abd398e682b0
-- title:
--   Lie Filt: det eq one of block Uni
-- statement:
--   The Lie Filt construction uses the det eq one of block Uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedMinorNorms.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAdaptedMinorNorms.lean#L16-L32

import Definitions.hex_69.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUniOne
import Definitions.hex_d3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAdaptedMinorNorms
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
noncomputable section
open GlobalTheory GlobalTheory.LieFilt

theorem GlobalTheory.LieFilt.det_eq_one_of_blockUni {ι : Type} [Fintype ι] [DecidableEq ι] (bl : ι → ℕ) {R : Type} [CommRing R]
    {N : Matrix ι ι R} (hN : BlockUni bl N) : N.det = 1 := by sorry
