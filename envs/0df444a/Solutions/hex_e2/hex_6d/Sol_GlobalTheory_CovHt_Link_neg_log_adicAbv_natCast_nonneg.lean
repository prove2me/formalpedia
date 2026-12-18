-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.neg_log_adicAbv_natCast_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:49:18.078504+00:00
-- url     : https://prove2.me/submissions/859e292d-9bec-422b-bd46-471da141cbfe

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution (F : Type) [Field F] [NumberField F] (p : ℕ) (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ -Real.log (NumberField.HeightOneSpectrum.adicAbv F v (p : F)) :=
  neg_nonneg.2 (Real.log_nonpos (by positivity) (NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F v p))
end GlobalTheory.CovHt.Link
