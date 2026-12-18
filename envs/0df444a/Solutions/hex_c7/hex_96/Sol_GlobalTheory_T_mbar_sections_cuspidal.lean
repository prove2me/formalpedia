-- Prove2me | solution 1 for GlobalTheory.T.mbar_sections_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T22:34:37.820827+00:00
-- url     : https://prove2.me/submissions/6aa8e211-4a95-454d-9b60-c0b9fdc64b66

import Mathlib
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_09.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidalStatement
import Theorems.hex_c5.hex_ba.Thm_GlobalTheory_CovHt_Link_ApproxSec_isCuspSec_of_mem_secs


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (L : CmList A) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (B : ℝ) (u : AllWt.Weight S.Dw) (r : ℚ), 0 < r → ∀ (k : s.Comp) (τ : ℕ), 1 ≤ τ → ∀ f ∈ (mbarOf P B (wtR L u) r k).secs τ, IsCuspSec Φ k (τ • u) f := by
  first | exact @GlobalTheory.CovHt.Link.ApproxSec.isCuspSec_of_mem_secs | exact GlobalTheory.CovHt.Link.ApproxSec.isCuspSec_of_mem_secs | (intros; apply GlobalTheory.CovHt.Link.ApproxSec.isCuspSec_of_mem_secs <;> assumption)
end _root_.GlobalTheory.T
