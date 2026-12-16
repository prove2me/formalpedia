-- Prove2me | Theorems.hex_06.hex_ba.Thm_GlobalTheory_ShFam_Hor_PerBasis_mult_conj_add_mult
-- name    : GlobalTheory.ShFam.Hor.PerBasis.mult_conj_add_mult
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:10:58.992684+00:00
-- url     : https://prove2.me/theorems/06ba3d87-13f7-56d9-9527-569100d95f39
-- title:
--   Per Basis: mult conj add mult
-- statement:
--   The Per Basis construction uses the mult conj add mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHermitianPeriodLatticeBasisSameSignature.lean#L13-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHermitianPeriodLatticeBasisSameSignature.lean#L13-L21

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_5e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbRtSq
import Definitions.hex_3a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHermitianPeriodLatticeBasisSameSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Matrix CategoryTheory.Obj Topology
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.PerBasis

theorem GlobalTheory.ShFam.Hor.PerBasis.mult_conj_add_mult {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (D : Datum H) (τ : E →+* ℂ) : D.mult (conjEmb τ) + D.mult τ = D.p + D.q := by sorry
